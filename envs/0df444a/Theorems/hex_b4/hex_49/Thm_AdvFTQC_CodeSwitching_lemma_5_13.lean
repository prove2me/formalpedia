-- Prove2me | Theorems.hex_b4.hex_49.Thm_AdvFTQC_CodeSwitching_lemma_5_13
-- name    : AdvFTQC.CodeSwitching.lemma_5_13
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-09T06:41:13.742561+00:00
-- url     : https://prove2.me/theorems/b44900f5-b6af-5711-b414-a2c967764617
-- title:
--   Lemma 5.13 — transversal logical Pauli gadgets $X^a$, $Z^a$ on a CSS subsystem code
-- statement:
--   Let $C=(C_X,C_Z)$ be an $[[n,k]]_q$ CSS subsystem code with CSS encoding map $\mathrm{Enc}$. For $\lambda_{\rm in},\lambda_{\rm run}\ge0$ let $\lambda_{\rm out}=\lambda_{\rm in}+\lambda_{\rm run}$. For $\Gamma\subseteq\mathbb C^{\mathbb F_q^{k'}\times\mathbb F_q^{k'}}$ let $D_{\rm in}=(C,\mathrm{Enc},\Gamma,2^{[n]}|_{\ge\lambda_{\rm in}})$ and $D_{\rm out}=(C,\mathrm{Enc},\Gamma,2^{[n]}|_{\ge\lambda_{\rm out}})$. Then for every $\alpha\in\{X,Z\}$ and every $a\in\mathbb F_q^k$ there is a quantum circuit $\mathcal Q$ using gate set $\{\alpha_*\}$, space $|N|=n$ and time $T=1$ such that $(\mathcal Q,2^{[n]}|_{\ge\lambda_{\rm run}},D_{\rm in},D_{\rm out})$ is a fault-tolerant gadget for the channel $\bar{\mathcal O}$ that applies the Pauli unitary $\alpha^a$.
--
--   **Formalization Note** `α = true` is $X$. $X^a$ is `pauli a 0` and $Z^a$ is `pauli 0 a` on the logical qudits $K$ (Definition 3.16). The gate set $\{\alpha_*\}$ is every single-qudit $X^b$ (resp. $Z^b$), $b\in\mathbb F_q$.
--
--   Differences from the source:
--   - encoding: α ∈ {X, Z} → α : Bool, true meaning X; reason: Lean convention; two values, same instances
--   - encoding: [[n, k]]_q code on the qudits [n], logical qudits [k], gauge qudits [k′] → finite types V, K, K′ (n = |V|, k = |K|, k′ = |K′|); the encoding map as a linear lift (EncodedCode); reason: Lean convention; every [[n, k]] code is an instance with V = Fin n, and conversely
--   - reading: Q uses gate set {α*}: each Q_t is a tensor product of gates of the set on disjoint qudits → UsesGateSet: each step is a product of gates of {α*} on pairwise disjoint qudits, qudits not acted on are idle, and CF postselection blocks (if any) partition the postselection coordinates M; reason: Definition 3.18 does not mention idle qudits, but the paper's own circuits leave qudits idle (as in mission III)
--   - encoding: a quantum circuit Q using space N and time T → existential finite qudit type N', time T : ℕ, postselection coordinates M and Q : Circuit F N' I O M T; space is Fintype.card N'; reason: Lean convention for "there exists a circuit"; the identification of N_in, N_out with the code qudits is the embedding of Definition 3.27
--   - encoding: E_run = 2^{[n]}|_{≥λ_run} (time T = 1) → badPow (atLeast (allSubsets N') λ_run) T together with T = 1; reason: 2^{N}|^{⊔T}_{≥λ} on N × [T] with T = 1 is 2^{N}|_{≥λ}; no instance changes
-- source:
--   Breuckmann, Golowich, Vazirani, Fault-Tolerant Quantum Computation with Adversarial Errors, arXiv:2608.16857v2, Lemma 5.13, p. 57

import Mathlib
import Definitions.hex_a1.hex_06.Def_AdvFTQC_CodeSwitching_LogicalOps
import Definitions.hex_54.hex_47.Def_AdvFTQC_CodeSwitching_FaultTolerance

open scoped BigOperators Matrix

namespace AdvFTQC.CodeSwitching

/-- **Lemma 5.13** (transversal logical Paulis; arXiv:2608.16857v2, p. 57). Let `C = (C_X, C_Z)` be
an `[[n, k]]_q` CSS subsystem code on the qudits `V` (logical register `K`, gauge register `K'`)
with CSS encoding map `Enc`. For `λ_in, λ_run ≥ 0` let `λ_out = λ_in + λ_run`. For a set `Γ` of
operators on `F_q^{K'}` let `D_in = (C, Enc, Γ, 2^{[n]}|_{≥λ_in})` and
`D_out = (C, Enc, Γ, 2^{[n]}|_{≥λ_out})`. Then for every `α ∈ {X, Z}` (`true` is `X`) and every
`a ∈ F_q^k` there is a quantum circuit `Q` using gate set `{α*}`, space `|N| = n` and time `T = 1`
such that `(Q, 2^{[n]}|_{≥λ_run}, D_in, D_out)` is a fault-tolerant gadget for the channel that
applies the Pauli unitary `α^a`. -/
theorem lemma_5_13 {F : Type} [Field F] [Fintype F] [DecidableEq F]
    {V K K' : Type} [Fintype V] [DecidableEq V] [Fintype K] [DecidableEq K] [Fintype K']
    [DecidableEq K']
    (D : EncodedCode F V K K') (hD : D.IsCSSEncoding)
    (lamIn lamRun : ℝ) (hIn : 0 ≤ lamIn) (hRun : 0 ≤ lamRun) (Γ : Set (Op F K'))
    (α : Bool) (a : K → F) :
    ∃ (N' : Type) (_ : Fintype N') (_ : DecidableEq N') (M : Type) (T : ℕ)
      (Q : Circuit F N' V V M T),
      Q.UsesGateSet (IsPauliGateOf α) ∧ Fintype.card N' = Fintype.card V ∧ T = 1 ∧
      IsFTGadget Q (badPow (atLeast (allSubsets N') lamRun) T)
        (⟨D, Γ, atLeast (allSubsets V) lamIn⟩ : DecoratedCode F V K K')
        (⟨D, Γ, atLeast (allSubsets V) (lamIn + lamRun)⟩ : DecoratedCode F V K K')
        {logicalPauli α a} := by sorry

end AdvFTQC.CodeSwitching
