-- Prove2me | Theorems.hex_72.hex_bb.Thm_AdvFTQC_ErrorCorrection_lemma_5_4
-- name    : AdvFTQC.ErrorCorrection.lemma_5_4
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-09T08:14:35.057426+00:00
-- url     : https://prove2.me/theorems/72bb054b-099c-5ce9-860b-ff39e2f45172
-- title:
--   Lemma 5.4 — fault-tolerant preparation (Item 1) and reset (Item 2) of logical $|0\rangle$, $|+\rangle$ on subsystem product codes
-- statement:
--   Let $\eta>0$ be an exponent for which Proposition 3.3 holds and $\mu=\mu(u,n,d)$. Let $u,n,d$ be positive integers; for $i\in[u]$ let $C^i=(C^i_X,C^i_Z)$ be an $[[n,k_i]]_q$ CSS non-subsystem code with CSS encoding map $\mathrm{Enc}_i:\mathbb F_q^{k_i}\to C^i_Z/C^{i\perp}_X$ whose classical codes $C^i_X,C^i_Z$ have distance $\ge d$. Let $N=\prod_i[n]$, $K=\prod_i[k_i]$ and $C=\bigotimes_iC^i$ the $[[|N|,|K|,D]]_q$ subsystem product code with product encoding map $\mathrm{Enc}:\mathbb F_q^K\oplus\mathbb F_q^{K'}\to(C_Z+C_X^\perp)/(C_Z\cap C_X^\perp)$. For $\lambda_{\rm run}\ge0$ let $\lambda_{\rm out}=16\mu un(1+un^2)\lambda_{\rm run}$ (18), $\Gamma^X_{\rm out}=\{|0^{K'}\rangle\langle0^{K'}|\}$, $\Gamma^Z_{\rm out}=\{|+^{K'}\rangle\langle+^{K'}|\}$ and $D^\alpha_{\rm out}=(C,\mathrm{Enc},\Gamma^\alpha_{\rm out},2^N|_{\ge\lambda_{\rm out}})$. Then for each $\alpha\in\{X,Z\}$:
--   1. With $D_{\rm in}=\emptyset$, there is a quantum circuit $\mathcal Q_\alpha$ using gate set $\{CX_*,\mathrm{Init}_*,CF_*\}$, space $|N'|\le(u+1)n^u$ and time $T\le4+un^2$ such that $(\mathcal Q_\alpha,2^{N'}|^{\sqcup T}_{\ge\lambda_{\rm run}},D_{\rm in},D^\alpha_{\rm out})$ is a fault-tolerant gadget for $\bar{\mathcal O}_\alpha:\mathbb C\to\mathbb C^{\mathbb F_q^K\times\mathbb F_q^K}$, $\bar{\mathcal O}_X(1)=|+^K\rangle\langle+^K|$, $\bar{\mathcal O}_Z(1)=|0^K\rangle\langle0^K|$.
--   2. With $\lambda_{\rm in}=D$ and $D_{\rm in}=(C,\mathrm{Enc},\Gamma_{\rm in}=\mathbb C^{\mathbb F_q^{K'}\times\mathbb F_q^{K'}},2^N|_{\ge\lambda_{\rm in}})$, there is a quantum circuit $\mathcal Q_\alpha$ using gate set $\{CX_*,\mathrm{Init}_*,CF_*\}$, space $|N'|\le(u+1)n^u$ and time $T\le4+un^2$ such that $(\mathcal Q_\alpha,2^{N'}|^{\sqcup T}_{\ge\lambda_{\rm run}},D_{\rm in},D^\alpha_{\rm out})$ is a fault-tolerant gadget for $\bar{\mathcal O}_\alpha=\mathrm{Init}_\alpha^{\otimes K}$.
--
--   **Formalization Note** `α = true` is $X$; $\Gamma^\alpha_{\rm out}$ is `initState (fun _ => !α)`. $D_{\rm in}=\emptyset$ is mission I's trivial code. $2^N|_{\ge D}$ is $\{E\subseteq N: D\le|E|\}$ with the distance $D\in\mathbb N_\infty$.
--
--   Differences from the source:
--   - reading: u, n, d ∈ ℕ (the paper does not define ℕ; it writes [n] = {1, …, n}, and its informal Definition 2.3 (p. 11) writes u ∈ ℕ and ℓ_i ∈ ℕ where Definition 4.1 (p. 33) has positive integers u and ℓ_i) → the parameters are positive integers (1 ≤ u, 1 ≤ n, 1 ≤ d); reason: the statement is false at the zero corners, so ℕ is read as the positive integers: at u = 0, µ(0, n, d) = 0 so λ_out = 0, the bad-set family 2^N|_{≥0} contains ∅, the only E_out-deviation is 0, and the nonzero output of Item 1 cannot be one; µ(u, n, 0) is undefined
--   - reading: µ = µ(u, n, d) is the filling constant of Proposition 3.3 with its absolute constant η → the statement is proved for every η > 0 for which the conclusion of Proposition 3.3 holds (hypotheses hη, hfill : HasFillingBound η); reason: Proposition 3.3 only asserts that some such η exists; quantifying over every admissible η is the paper's use of µ and specializes to the η of Proposition 3.3
--   - reading: Q uses gate set {CX*, Init*, CF*}: each Q_t is a tensor product of gates of the set on disjoint qudits → UsesGateSet IsCXInitCF: each step is a product of gates of the set on pairwise disjoint qudits, qudits not acted on are idle, and the CF postselection blocks partition the postselection coordinates M; reason: Definition 3.18 does not mention idle qudits, but the paper's own circuits (Algorithm 1, step 1) leave qudits idle
--   - encoding: a quantum circuit Q using space N' and time T → existential finite qudit type N' with N ↪ N', time T : ℕ, postselection coordinates M, and Q : Circuit F N' I O M T; reason: Lean convention for "there exists a circuit"; the identification of N_in, N_out with the code qudits is the embedding of Definition 3.27
--   - encoding: For λ_in, λ_run ≥ 0 … (Item 2: λ_in = D) → only λ_run is bound; Item 2 uses λ_in = D; reason: λ_in plays no role in Item 1 and is fixed to D in Item 2
--   - encoding: E_in = 2^N|_{≥λ_in} with λ_in = D → {E : C.dist ≤ |E|} with C.dist ∈ ℕ∞; reason: equal to 2^N|_{≥D} for finite D; when |K| = 0 the paper's D (a minimum over the empty set) is undefined and the Lean value ∞ gives the empty family
--   - encoding: Ō_α : C → C^{F^K × F^K}; D_in = ∅ → prepSup K α : SupOp F Empty K and trivialCode; reason: a superoperator on zero qudits is a map from C
--   - encoding: α ∈ {X, Z} → α : Bool, true = X; reason: naming
--   - encoding: ℓ ∈ ℕ, the size of the external system [ℓ] (Definition 3.27; Claim 5.3) → ℓ ranges over all of ℕ, including ℓ = 0 (no external system); reason: under the positive-integer reading of ℕ this adds the instance ℓ = 0, which follows from ℓ = 1 by adjoining one external qudit in the state |0⟩⟨0| and contracting the output with ⟨0|·|0⟩ on it (Pauli deviations map to Pauli deviations); no instance changes
-- source:
--   Breuckmann, Golowich, Vazirani, Fault-Tolerant Quantum Computation with Adversarial Errors, arXiv:2608.16857v2, Lemma 5.4, p. 46

import Mathlib
import Definitions.hex_11.hex_ec.Def_AdvFTQC_ErrorCorrection_GateSet
import Definitions.hex_9a.hex_be.Def_AdvFTQC_ErrorCorrection_Filling
import Definitions.hex_8e.hex_ef.Def_AdvFTQC_ErrorCorrection_LogicalOps

open scoped BigOperators Matrix

namespace AdvFTQC.ErrorCorrection

/-- **Lemma 5.4** (fault-tolerant initialization and reset on subsystem product codes;
arXiv:2608.16857v2, p. 46). Let `η > 0` be an exponent for which Proposition 3.3 holds and
`µ = µ(u, n, d)`. Let `u, n, d` be positive integers, `C^i` (`i ∈ [u]`) `[[n, k_i]]_q` CSS
non-subsystem codes with CSS encoding maps `Enc_i` whose classical codes have distance `≥ d`, and
`C = ⊗_i C^i` the `[[|N|, |K|, D]]_q` subsystem product code with product encoding map `Enc`. For
`λ_run ≥ 0` let `λ_out = 16µun(1 + un²) λ_run` (18), `Γ^X_out = {|0^{K'}⟩⟨0^{K'}|}`,
`Γ^Z_out = {|+^{K'}⟩⟨+^{K'}|}` and `D^α_out = (C, Enc, Γ^α_out, 2^N|_{≥λ_out})`. Then for each
`α ∈ {X, Z}` (`true` is `X`):
1. (preparation) there is a circuit `Q_α` with no input qudits (`D_in = ∅`) using gate set
   `{CX*, Init*, CF*}`, space `|N'| ≤ (u + 1)n^u` and time `T ≤ 4 + un²` such that
   `(Q_α, 2^{N'}|^{⊔T}_{≥λ_run}, ∅, D^α_out)` is a fault-tolerant gadget for `Ō_X(1) = |+^K⟩⟨+^K|`,
   `Ō_Z(1) = |0^K⟩⟨0^K|`;
2. (reset) with `λ_in = D` and `D_in = (C, Enc, all operators on F_q^{K'}, 2^N|_{≥λ_in})`, there is
   a circuit `Q_α` using gate set `{CX*, Init*, CF*}`, space `|N'| ≤ (u + 1)n^u` and time
   `T ≤ 4 + un²` such that `(Q_α, 2^{N'}|^{⊔T}_{≥λ_run}, D_in, D^α_out)` is a fault-tolerant gadget
   for `Init_α^{⊗K}`.
`2^N|_{≥D}` is `{E ⊆ N : D ≤ |E|}` with the distance `D ∈ ℕ∞` (empty when `D = ∞`). -/
theorem lemma_5_4 (η : ℝ) (hη : 0 < η) (hfill : HasFillingBound η)
    {F : Type} [Field F] [Fintype F] [DecidableEq F]
    (u n d : ℕ) (hu : 1 ≤ u) (hn : 1 ≤ n) (hd : 1 ≤ d) (k : Fin u → ℕ)
    (Ci : ∀ i, EncodedCode F (Fin n) (Fin (k i)) Empty)
    (hCiX : ∀ i, (d : ℕ∞) ≤ AdvFTQC.Codes.codeDistance (Ci i).CX)
    (hCiZ : ∀ i, (d : ℕ∞) ≤ AdvFTQC.Codes.codeDistance (Ci i).CZ)
    {K' : Type} [Fintype K'] [DecidableEq K']
    (C : EncodedCode F (Fin u → Fin n) (∀ i, Fin (k i)) K') (hC : IsProductEncoding Ci C)
    (lamRun : ℝ) (hRun : 0 ≤ lamRun) :
    (∀ α : Bool, ∃ (N' : Type) (_ : Fintype N') (_ : DecidableEq N') (M : Type) (T : ℕ)
      (Q : Circuit F N' Empty (Fin u → Fin n) M T),
      Q.UsesGateSet IsCXInitCF ∧ Fintype.card N' ≤ (u + 1) * n ^ u ∧ T ≤ 4 + u * n ^ 2 ∧
      IsFTGadget Q (badPow (atLeast (allSubsets N') lamRun) T) trivialCode
        (⟨C, {AdvFTQC.Gadgets.initState (fun _ => !α)}, atLeast (allSubsets _)
          (16 * fillingConst η u n d * u * n * (1 + u * n ^ 2) * lamRun)⟩ :
          DecoratedCode F _ _ _)
        {prepSup (∀ i, Fin (k i)) α}) ∧
    (∀ α : Bool, ∃ (N' : Type) (_ : Fintype N') (_ : DecidableEq N') (M : Type) (T : ℕ)
      (Q : Circuit F N' (Fin u → Fin n) (Fin u → Fin n) M T),
      Q.UsesGateSet IsCXInitCF ∧ Fintype.card N' ≤ (u + 1) * n ^ u ∧ T ≤ 4 + u * n ^ 2 ∧
      IsFTGadget Q (badPow (atLeast (allSubsets N') lamRun) T)
        (⟨C, Set.univ, {e | C.dist ≤ (e.card : ℕ∞)}⟩ : DecoratedCode F _ _ _)
        (⟨C, {AdvFTQC.Gadgets.initState (fun _ => !α)}, atLeast (allSubsets _)
          (16 * fillingConst η u n d * u * n * (1 + u * n ^ 2) * lamRun)⟩ :
          DecoratedCode F _ _ _)
        {if α then AdvFTQC.Gadgets.initX (∀ i, Fin (k i)) else AdvFTQC.Gadgets.initZ (∀ i, Fin (k i))}) := by sorry

end AdvFTQC.ErrorCorrection
