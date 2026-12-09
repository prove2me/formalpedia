-- Prove2me | Theorems.hex_93.hex_2c.Thm_AdvFTQC_ErrorCorrection_lemma_5_18
-- name    : AdvFTQC.ErrorCorrection.lemma_5_18
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-09T08:14:35.868889+00:00
-- url     : https://prove2.me/theorems/932cd365-89ee-5420-a686-7658a4276361
-- title:
--   Lemma 5.18 — fault-tolerant logical classical function gates $CF_{\alpha,f}$ on disjoint unions of subsystem product codes (corrected: encoding map into $(C_Z+C_X^\perp)/(C_Z\cap C_X^\perp)$)
-- statement:
--   Let $\eta>0$ be an exponent for which Proposition 3.3 holds and $\mu=\mu(u,n,d)$. Let $\bar b,u,n,d$ be positive integers; for $b\in[\bar b]$ and $i\in[u]$ let $C^i_b$ be an $[[n,k_i]]_q$ CSS non-subsystem code with CSS encoding map $\mathrm{Enc}^i_b:\mathbb F_q^{k_i}\to(C^i_b)_Z/(C^i_b)_X^\perp$ whose classical codes have distance $\ge d$. Let $C_b=\bigotimes_iC^i_b$ be the $[[|N_b|,|K_b|,\ge D]]_q$ subsystem product code with product encoding map $\mathrm{Enc}_b$, $N_b=\prod_i[n]$, $K_b=\prod_i[k_i]$, and let $(C,\mathrm{Enc})=\bigsqcup_b(C_b,\mathrm{Enc}_b)$ be the disjoint union code on $N=\bigsqcup_bN_b$, $K=\bigsqcup_bK_b$, so that $\mathrm{Enc}:\mathbb F_q^K\oplus\mathbb F_q^{K'}\to(C_Z+C_X^\perp)/(C_Z\cap C_X^\perp)$. Let $\lambda_{\rm in}=D/2$, $\lambda_{\rm out}=50\bar b\mu u^2n^3\lambda_{\rm run}$ for $\lambda_{\rm run}\ge0$, $\Gamma^X_{\rm out}=\{|0^{K'}\rangle\langle0^{K'}|\}$, $\Gamma^Z_{\rm out}=\{|+^{K'}\rangle\langle+^{K'}|\}$, $\Gamma^\alpha_{\rm in}=\mathbb C^{\mathbb F_q^{K'}\times\mathbb F_q^{K'}}$, $D^\alpha_{\rm in}=(C,\mathrm{Enc},\Gamma^\alpha_{\rm in},2^N|_{\ge\lambda_{\rm in}})$ and $D^\alpha_{\rm out}=(C,\mathrm{Enc},\Gamma^\alpha_{\rm out},2^N|_{\ge\lambda_{\rm out}})$. Then for $\alpha\in\{X,Z\}$ and every function $f:\mathbb F_q^K\to\mathbb F_q^K$ there is a quantum circuit $\mathcal Q_{\alpha,f}$ using gate set $\{CX_*,\mathrm{Init}_*,CF_*\}$, space $|N'|\le\bar b(u+2)n^u$ and time $T\le5+un^2$ such that $(\mathcal Q_{\alpha,f},2^{N'}|^{\sqcup T}_{\ge\lambda_{\rm run}},D^\alpha_{\rm in},D^\alpha_{\rm out})$ is a fault-tolerant gadget for $\bar{\mathcal O}_{\alpha,f}=\{CF^{\bar\zeta}_{\alpha,f}:\bar\zeta\in\mathbb C^{\mathbb F_q^K}\}$.
--
--   **Formalization Note** `α = true` is $X$. $K=\bigsqcup_bK_b$ is the sigma type `Σ b, ∀ i, Fin (k i)`, and $CF^{\bar\zeta}_{\alpha,f}$ acts on it (`cfOn`). $D$ is a natural number with $D\le\mathrm{dist}(C_b)$ for every $b$.
--
--   Differences from the source:
--   - reading: b̄, u, n, d ∈ ℕ (the paper does not define ℕ; it writes [n] = {1, …, n}, and its informal Definition 2.3 (p. 11) writes u ∈ ℕ and ℓ_i ∈ ℕ where Definition 4.1 (p. 33) has positive integers u and ℓ_i) → the parameters are positive integers (1 ≤ b̄, 1 ≤ u, 1 ≤ n, 1 ≤ d); reason: the statement is false at the zero corners, so ℕ is read as the positive integers: at b̄ = 0 (or u = 0, where µ = 0) λ_out = 0, so ∅ is a bad output set and the only E_out-deviation is 0, while for D ≥ 1 the input family 2^∅|_{≥D/2} is empty and nonzero inputs are allowed; µ(u, n, 0) is undefined
--   - reading: µ = µ(u, n, d) is the filling constant of Proposition 3.3 with its absolute constant η → the statement is proved for every η > 0 for which the conclusion of Proposition 3.3 holds (hypotheses hη, hfill : HasFillingBound η); reason: Proposition 3.3 only asserts that some such η exists; quantifying over every admissible η is the paper's use of µ and specializes to the η of Proposition 3.3
--   - reading: Q uses gate set {CX*, Init*, CF*}: each Q_t is a tensor product of gates of the set on disjoint qudits → UsesGateSet IsCXInitCF: each step is a product of gates of the set on pairwise disjoint qudits, qudits not acted on are idle, and the CF postselection blocks partition the postselection coordinates M; reason: Definition 3.18 does not mention idle qudits, but the paper's own circuits (Algorithm 1, step 1) leave qudits idle
--   - encoding: a quantum circuit Q using space N' and time T → existential finite qudit type N' with N ↪ N', time T : ℕ, postselection coordinates M, and Q : Circuit F N' I O M T; reason: Lean convention for "there exists a circuit"; the identification of N_in, N_out with the code qudits is the embedding of Definition 3.27
--   - correction: Enc : F^K ⊕ F^{K'} → (C_Z + C_X)/(C_Z ∩ C_X^⊥) → Enc a CSS encoding map onto (C_Z + C_X^⊥)/(C_Z ∩ C_X^⊥) (mission I's IsCSSEncoding, required of D_in and D_out by IsFTGadget); reason: typo: Definition 3.10 (p. 22) and the identical sentence of Lemmas 5.2 and 5.4 (pp. 38, 46) have C_X^⊥; the disjoint union of CSS encoding maps (Definition 3.26) maps onto (C_Z + C_X^⊥)/(C_Z ∩ C_X^⊥). No case is excluded
--   - reading: "(Q_{α,f}, E_run, D_in, D_out) forms a fault-tolerant gadget" after defining D^α_in, D^α_out → the gadget uses D^α_in and D^α_out; reason: D_in, D_out are not defined in the lemma; the superscript α is dropped on p. 62
--   - reading: C_b the [[|N_b|, |K_b|, ≥ D]]_q subsystem product code (D not otherwise introduced) → D : ℕ with D ≤ dist(C_b) for every b; reason: D is a free parameter of the lemma bounding every block's distance
--   - encoding: N = ⊔_b N_b, K = ⊔_b K_b, K' = ⊔_b K'_b → sigma types over Fin b̄; (C, Enc) = unionEnc Cb; reason: Definition 3.26 with sigma types
--   - encoding: ℓ ∈ ℕ, the size of the external system [ℓ] (Definition 3.27; Claim 5.3) → ℓ ranges over all of ℕ, including ℓ = 0 (no external system); reason: under the positive-integer reading of ℕ this adds the instance ℓ = 0, which follows from ℓ = 1 by adjoining one external qudit in the state |0⟩⟨0| and contracting the output with ⟨0|·|0⟩ on it (Pauli deviations map to Pauli deviations); no instance changes
-- source:
--   Breuckmann, Golowich, Vazirani, Fault-Tolerant Quantum Computation with Adversarial Errors, arXiv:2608.16857v2, Lemma 5.18, pp. 61-62

import Mathlib
import Definitions.hex_11.hex_ec.Def_AdvFTQC_ErrorCorrection_GateSet
import Definitions.hex_9a.hex_be.Def_AdvFTQC_ErrorCorrection_Filling
import Definitions.hex_8e.hex_ef.Def_AdvFTQC_ErrorCorrection_LogicalOps

open scoped BigOperators Matrix

namespace AdvFTQC.ErrorCorrection

/-- **Lemma 5.18** (fault-tolerant logical classical function gates; arXiv:2608.16857v2, pp. 61-62).
Let `η > 0` be an exponent for which Proposition 3.3 holds and `µ = µ(u, n, d)`. Let `b̄, u, n, d`
be positive integers and, for `b ∈ [b̄]`, `i ∈ [u]`, `C^i_b` `[[n, k_i]]_q` CSS non-subsystem codes
with CSS encoding maps `Enc^i_b` whose classical codes have distance `≥ d`; let `C_b = ⊗_i C^i_b`
be the subsystem product code with product encoding map `Enc_b`, of distance `≥ D`, and
`(C, Enc) = ⊔_b (C_b, Enc_b)` the disjoint union code on `N = ⊔_b N_b`, `K = ⊔_b K_b`. Let
`λ_in = D/2`, `λ_out = 50 b̄ µ u² n³ λ_run` (`λ_run ≥ 0`), `Γ^X_out = {|0^{K'}⟩⟨0^{K'}|}`,
`Γ^Z_out = {|+^{K'}⟩⟨+^{K'}|}`, `D^α_in = (C, Enc, all operators on F_q^{K'}, 2^N|_{≥λ_in})`,
`D^α_out = (C, Enc, Γ^α_out, 2^N|_{≥λ_out})`. Then for `α ∈ {X, Z}` (`true` is `X`) and every
function `f : F_q^K → F_q^K` there is a circuit `Q_{α,f}` using gate set `{CX*, Init*, CF*}`,
space `|N'| ≤ b̄ (u + 2) n^u` and time `T ≤ 5 + un²` such that
`(Q_{α,f}, 2^{N'}|^{⊔T}_{≥λ_run}, D^α_in, D^α_out)` is a fault-tolerant gadget for
`Ō_{α,f} = {CF^ζ̄_{α,f} : ζ̄ ∈ C^{F_q^K}}`. -/
theorem lemma_5_18 (η : ℝ) (hη : 0 < η) (hfill : HasFillingBound η)
    {F : Type} [Field F] [Fintype F] [DecidableEq F]
    (bbar u n d : ℕ) (hb : 1 ≤ bbar) (hu : 1 ≤ u) (hn : 1 ≤ n) (hd : 1 ≤ d) (k : Fin u → ℕ)
    (Ci : ∀ (_ : Fin bbar) (i : Fin u), EncodedCode F (Fin n) (Fin (k i)) Empty)
    (hCiX : ∀ b i, (d : ℕ∞) ≤ AdvFTQC.Codes.codeDistance (Ci b i).CX)
    (hCiZ : ∀ b i, (d : ℕ∞) ≤ AdvFTQC.Codes.codeDistance (Ci b i).CZ)
    {K' : Fin bbar → Type} [∀ b, Fintype (K' b)] [∀ b, DecidableEq (K' b)]
    (Cb : ∀ b, EncodedCode F (Fin u → Fin n) (∀ i, Fin (k i)) (K' b))
    (hCb : ∀ b, IsProductEncoding (Ci b) (Cb b))
    (D : ℕ) (hD : ∀ b, (D : ℕ∞) ≤ (Cb b).dist)
    (lamRun : ℝ) (hRun : 0 ≤ lamRun)
    (α : Bool) (f : ((Σ _ : Fin bbar, ∀ i, Fin (k i)) → F) → ((Σ _ : Fin bbar, ∀ i, Fin (k i)) → F)) :
    ∃ (N' : Type) (_ : Fintype N') (_ : DecidableEq N') (M : Type) (T : ℕ)
      (Q : Circuit F N' (Σ _ : Fin bbar, Fin u → Fin n) (Σ _ : Fin bbar, Fin u → Fin n) M T),
      Q.UsesGateSet IsCXInitCF ∧ Fintype.card N' ≤ bbar * ((u + 2) * n ^ u) ∧
      T ≤ 5 + u * n ^ 2 ∧
      IsFTGadget Q (badPow (atLeast (allSubsets N') lamRun) T)
        (⟨unionEnc Cb, Set.univ, atLeast (allSubsets _) ((D : ℝ) / 2)⟩ : DecoratedCode F _ _ _)
        (⟨unionEnc Cb, {AdvFTQC.Gadgets.initState (fun _ => !α)}, atLeast (allSubsets _)
          (50 * bbar * fillingConst η u n d * u ^ 2 * n ^ 3 * lamRun)⟩ : DecoratedCode F _ _ _)
        {O | ∃ ζbar : ((Σ _ : Fin bbar, ∀ i, Fin (k i)) → F) → ℂ, O = cfOn α f ζbar} := by sorry

end AdvFTQC.ErrorCorrection
