-- Prove2me | Theorems.hex_bb.hex_15.Thm_AdvFTQC_AlphabetReduction_lemma_7_4
-- name    : AdvFTQC.AlphabetReduction.lemma_7_4
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-09T09:02:34.499333+00:00
-- url     : https://prove2.me/theorems/bb157aca-1c30-5557-927f-3a516c9895fd
-- title:
--   Lemma 7.4 — exact simulation of each $\mathbb F_{q'}$ gate by an $\mathbb F_q$ circuit with space $16\kappa^3$ and time $32\log\kappa+250$
-- statement:
--   Let $q$ be a prime power, $\kappa\in\mathbb N$, $q'=q^\kappa$, and $\phi_{q,q'}:\mathbb F_q^\kappa\cong\mathbb F_{q'}$ the fixed $\mathbb F_q$-linear isomorphism (Definition 7.3). Let $G\in\{H_*,X_*,Z_*,CX_*,CCX_*,\mathrm{Init}_*\}$ be a gate over $q'$-dimensional qudits acting on $\bar b$ qudits. Then there is a circuit $\bar{\mathcal Q}=\bar{\mathcal Q}_G$ over $q$-dimensional qudits with the following properties:
--   * it uses gate set $\{H_*,X_*,Z_*,CX_*,CCX_*,\mathrm{Init}_*\}$;
--   * it has $\kappa\cdot\bar b$ input and output qudits;
--   * it uses space $|N|\le16\kappa^3$ and time $T\le32\log_2\kappa+250$;
--   * $\phi^{\otimes\bar b}_{q,q'}\circ\bar{\mathcal Q}=G\circ\phi^{\otimes\bar b}_{q,q'}$ (52) as channels: $\phi(\bar{\mathcal Q}(\rho))=G(\phi(\rho))$ for every operator $\rho$ on the input qudits.
--
--   Differences from the source:
--   - encoding: q' = q^κ with F_q ⊆ F_{q'} → finite fields F, F' with [Algebra F F'] and card F' = (card F)^κ; reason: ϕ_{q,q'} is F_q-linear, so F_{q'} carries the F_q-structure of the subfield
--   - encoding: ϕ_{q,q'} an arbitrary fixed F_q-linear isomorphism → ∀ φ : (Fin κ → F) ≃ₗ[F] F', before ∃ Q̄; reason: the circuit is constructed from the fixed ϕ
--   - encoding: G ∈ {H*, X*, Z*, CX*, CCX*, Init*} as a b̄-qudit gate and its channel → G : SimGate F' with G.arity = b̄ and the superoperator G.sup; reason: one constructor per gate of Definition 3.13 (H* is H and H†)
--   - encoding: the channel associated to the circuit Q̄; κ·b̄ input and output qudits → Q.postRun ζ for every postselection ζ (no CF gates); inputs and outputs Σ _ : Fin b̄, Fin κ; reason: Definition 3.18
--   - encoding: a quantum circuit using space |N| and time T → existential finite qudit type N, postselection coordinates M, time T : ℕ and Q : Circuit F N I O M T with IsWellFormed; space is Fintype.card N; reason: Lean convention for 'there is a circuit' (as in missions I-V)
-- source:
--   Breuckmann, Golowich, Vazirani, Fault-Tolerant Quantum Computation with Adversarial Errors, arXiv:2608.16857v2, Lemma 7.4, p. 85

import Mathlib
import Definitions.hex_d6.hex_29.Def_AdvFTQC_AlphabetReduction_FieldExt

open scoped BigOperators Matrix

namespace AdvFTQC.AlphabetReduction

/-- **Lemma 7.4** (arXiv:2608.16857v2, p. 85). Let `q` be a prime power, `κ ∈ ℕ` and `q' = q^κ`
(`F = F_q ⊆ F' = F_{q'}` finite fields with `|F'| = |F|^κ`), and let `ϕ_{q,q'} : F_q^κ ≅ F_{q'}` be
any `F_q`-linear isomorphism (Definition 7.3). For every gate `G ∈ {H*, X*, Z*, CX*, CCX*, Init*}`
over `q'`-dimensional qudits, acting on `b̄` qudits, there is a quantum circuit `Q̄ = Q̄_G` over
`q`-dimensional qudits using gate set `{H*, X*, Z*, CX*, CCX*, Init*}`, with `κ · b̄` input and output
qudits (`[b̄] × [κ]`), space `|N| ≤ 16κ³` and time `T ≤ 32 log₂ κ + 250`, such that
`ϕ^{⊗b̄}_{q,q'} ∘ Q̄ = G ∘ ϕ^{⊗b̄}_{q,q'}` (52) as channels: `ϕ(Q̄(ρ)) = G(ϕ(ρ))` for every operator `ρ`
on the input qudits. -/
theorem lemma_7_4 {F F' : Type} [Field F] [Fintype F] [DecidableEq F] [Field F'] [Fintype F']
    [DecidableEq F'] [Algebra F F'] (κ : ℕ) (hq : Fintype.card F' = Fintype.card F ^ κ)
    (φ : (Fin κ → F) ≃ₗ[F] F') (G : SimGate F') :
    ∃ (N : Type) (_ : Fintype N) (_ : DecidableEq N) (M : Type) (T : ℕ)
      (Q : Circuit F N (Σ _ : Fin G.arity, Fin κ) (Σ _ : Fin G.arity, Fin κ) M T),
      Q.IsWellFormed ∧ Q.UsesGateSet IsGateNoCF ∧
      (Fintype.card N : ℝ) ≤ 16 * (κ : ℝ) ^ 3 ∧ (T : ℝ) ≤ 32 * Real.logb 2 κ + 250 ∧
      ∀ (ζ : M → ℂ) (ρ : AdvFTQC.Gadgets.Op F (Σ _ : Fin G.arity, Fin κ)),
        phiOp (phiLabels (Fin G.arity) φ) (Q.postRun ζ ρ) =
          G.sup (phiOp (phiLabels (Fin G.arity) φ) ρ) := by sorry

end AdvFTQC.AlphabetReduction
