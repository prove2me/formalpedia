-- Prove2me | Theorems.hex_cc.hex_8e.Thm_AdvFTQC_ErrorCorrection_claim_5_3
-- name    : AdvFTQC.ErrorCorrection.claim_5_3
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-09T08:14:24.914786+00:00
-- url     : https://prove2.me/theorems/cc8ed55f-0a6d-5092-9edf-e4fce6bbc62d
-- title:
--   Claim 5.3 — output of the noisy $Z$-error-correction circuit $\mathcal Q_Z$ on a Pauli-corrupted code state
-- statement:
--   Setting of Lemma 5.2: $\eta>0$ an exponent for which Proposition 3.3 holds, $\mu=\mu(u,n,d)$; $u,n,d$ positive integers; for $i\in[u]$, $C^i$ an $[[n,k_i]]_q$ CSS non-subsystem code with CSS encoding map $\mathrm{Enc}_i$ whose classical codes $C^i_X,C^i_Z$ have distance $\ge d$; $C=\bigotimes_iC^i$ with product encoding map $\mathrm{Enc}$; $\lambda_{\rm run}\ge0$. Let $H^i_Z\in\mathbb F_q^{m_i\times n}$ be full-rank with $C^i_Z=\ker(H^i_Z)$, $H_Z$ their product-code parity-check matrix, $\mathrm{Dec}_Z$ a decoder for $H_Z$ and $C_X^\perp$, and $\mathcal Q_Z=\mathrm{ErrCorr}(\cdot;Z,(H^i_Z)_i,\mathrm{Dec}_Z)$ (Algorithms 1 and 2; $T/2=3+\sum_in\,m_i$ time steps on $N'=N\sqcup A$).
--
--   Let $\ell\in\mathbb N$, $\rho\in\mathbb C^{\mathbb F_q^{|K|+\ell}\times\mathbb F_q^{|K|+\ell}}$, $g_X,g'_X\in C_X^\perp$, $e_X,e'_X,e_Z,e'_Z\in\mathbb F_q^N$, and
--   $$\sigma=X^{g_X+e_X}Z^{e_Z}\,\mathrm{Enc}(\rho\otimes|0^{K'}\rangle\langle0^{K'}|)\mathrm{Enc}^\dagger(Z^\dagger)^{e'_Z}(X^\dagger)^{g'_X+e'_X},$$
--   where $\mathrm{Enc}$ acts on the $K$-register of $\rho$ together with $|0^{K'}\rangle\langle0^{K'}|$. Let $\mathcal F$ be a $2^{N'}|^{\sqcup T/2}_{\ge\lambda_{\rm run}}$-avoiding Pauli fault and $\zeta$ a postselection for $\mathcal Q_Z$. Then
--   $$\mathcal Q_Z[\mathcal F,\zeta]\otimes I_\ell(\sigma)\propto X^{\tilde c_X+\tilde e_X}Z^{\tilde e_Z}\,\mathrm{Enc}(\rho\otimes|0^{K'}\rangle\langle0^{K'}|)\mathrm{Enc}^\dagger(Z^\dagger)^{\tilde e'_Z}(X^\dagger)^{\tilde c'_X+\tilde e'_X}$$
--   for some $\tilde c_X,\tilde c'_X\in C_Z$ and $\tilde e_X,\tilde e'_X,\tilde e_Z,\tilde e'_Z\in\mathbb F_q^N$ with
--   $|\tilde c_X-C_X^\perp|\le2|e_X|+4\mu un(1+un^2)\lambda_{\rm run}$, $|\tilde c'_X-C_X^\perp|\le2|e'_X|+4\mu un(1+un^2)\lambda_{\rm run}$, $|\tilde e_X|,|\tilde e'_X|\le4\mu un(1+un^2)\lambda_{\rm run}$ and $|\tilde e_Z-e_Z|,|\tilde e'_Z-e'_Z|\le2n(1+un^2)\lambda_{\rm run}$, where $|a-B|=\min_{b\in B}|a-b|$.
--
--   **Formalization Note** The Pauli operators act on the code qudits $N$ and as the identity on the external system $[\ell]$. $\propto$ is equality up to a complex factor, which may be $0$ (the case in which the syndrome measurement collapses the state, p. 44). The circuit $\mathcal Q_Z$ is the explicit `errCorrCircuit false HZ dec` (item `ErrCorr`), not an arbitrary circuit.
--
--   Differences from the source:
--   - reading: u, n, d ∈ ℕ (the paper does not define ℕ; it writes [n] = {1, …, n}, and its informal Definition 2.3 (p. 11) writes u ∈ ℕ and ℓ_i ∈ ℕ where Definition 4.1 (p. 33) has positive integers u and ℓ_i) → the parameters are positive integers (1 ≤ u, 1 ≤ n, 1 ≤ d); reason: the statement is false at the zero corners, so ℕ is read as the positive integers: at u = 0 there is one data qudit and no syndrome, µ(0, n, d) = 0, so the bound |ẽ_X| ≤ 4µun(1 + un²)λ_run = 0 fails for an X fault on the data qudit in the last step (λ_run > 1, g_X = e_X = 0: c̃_X must lie in C_X^⊥ = {0}); µ(u, n, 0) is undefined
--   - reading: µ = µ(u, n, d) is the filling constant of Proposition 3.3 with its absolute constant η → the statement is proved for every η > 0 for which the conclusion of Proposition 3.3 holds (hypotheses hη, hfill : HasFillingBound η); reason: Proposition 3.3 only asserts that some such η exists; quantifying over every admissible η is the paper's use of µ and specializes to the η of Proposition 3.3
--   - reading: Dec_Z(s) computes "the vector" s' ∈ im(H_Z) closest to s and "the vector" c with H_Z c = s' closest to C_X^⊥ → any decoder with both minimality properties (IsSyndromeDecoder); the claim is stated for every one; reason: the paper does not say how ties are broken; its proof uses only the two minimality properties
--   - reading: Algorithm 1 initializes the |S| syndrome qudits; Line 3 of Algorithm 2 takes |N| − |S| further ancillas → step 1 of Q_Z initializes the whole ancilla block of max{|S|, |N|} qudits to |0⟩; reason: Definition 3.18 requires Q_1 to initialize every non-input qudit
--   - encoding: Q_Z = ErrCorr(·; Z, (H^i_Z)_i, Dec_Z) with full-rank H^i_Z ∈ F^{m_i × n} → errCorrCircuit false HZ dec on DataQ ⊕ AncQ, rank (HZ i) = m i, ker (HZ i) = C^i_Z; the syndrome register is the first |S| ancillas and σ₂ the first |N|, via Fintype.equivFin; reason: the paper leaves the qudit layout implicit; the layout fixes no choice the claim depends on
--   - encoding: σ̃ ∝ τ → ∃ c : ℂ, σ̃ = c • τ; reason: proportionality, including the zero factor used on p. 44
--   - generalization: Lemma 5.2's setting, in which the claim sits, also fixes λ_in ≥ 0 with (11) 2λ_in + 4n(1 + µu)(1 + un²)λ_run < D → λ_in and (11) are not hypotheses; reason: the claim's statement and its proof (pp. 43-45) never use λ_in or (11); adding them back specializes the Lean statement to the paper's
--   - encoding: ℓ ∈ ℕ, the size of the external system [ℓ] (Definition 3.27; Claim 5.3) → ℓ ranges over all of ℕ, including ℓ = 0 (no external system); reason: under the positive-integer reading of ℕ this adds the instance ℓ = 0, which follows from ℓ = 1 by adjoining one external qudit in the state |0⟩⟨0| and contracting the output with ⟨0|·|0⟩ on it (Pauli deviations map to Pauli deviations); no instance changes
-- source:
--   Breuckmann, Golowich, Vazirani, Fault-Tolerant Quantum Computation with Adversarial Errors, arXiv:2608.16857v2, Claim 5.3, p. 41

import Mathlib
import Definitions.hex_ca.hex_26.Def_AdvFTQC_ErrorCorrection_ErrCorr
import Definitions.hex_e6.hex_8b.Def_AdvFTQC_ErrorCorrection_FaultTolerance

open scoped BigOperators Matrix

namespace AdvFTQC.ErrorCorrection

/-- **Claim 5.3** (in the proof of Lemma 5.2; arXiv:2608.16857v2, p. 41). Setting of Lemma 5.2:
`η > 0` an exponent for which Proposition 3.3 holds, `µ = µ(u, n, d)`, positive integers `u, n, d`,
`[[n, k_i]]_q` CSS non-subsystem factor codes `C^i` with CSS encoding maps whose classical codes have
distance `≥ d`, the subsystem product `C = ⊗_i C^i` with product encoding map `Enc`, and
`λ_run ≥ 0`. Let `H^i_Z ∈ F_q^{m_i × n}` be full-rank parity-check matrices with
`C^i_Z = ker(H^i_Z)`, `H_Z` their product-code parity-check matrix, `Dec_Z` a decoder for `H_Z` and
`C_X^⊥`, and `Q_Z = ErrCorr(·; Z, (H^i_Z)_i, Dec_Z)` (Algorithms 1 and 2), which runs for
`T/2 = 3 + Σ_i n m_i` steps on `N' = N ⊔ A`.

For `ℓ ∈ ℕ`, `ρ ∈ C^{F^{K ⊔ [ℓ]} × F^{K ⊔ [ℓ]}}`, `g_X, g'_X ∈ C_X^⊥` and
`e_X, e'_X, e_Z, e'_Z ∈ F_q^N`, let
`σ = X^{g_X+e_X} Z^{e_Z} Enc(ρ ⊗ |0^{K'}⟩⟨0^{K'}|) Enc† (Z†)^{e'_Z} (X†)^{g'_X+e'_X}`. Then for
every `2^{N'}|^{⊔T/2}_{≥λ_run}`-avoiding Pauli fault `F` and every postselection `ζ` for `Q_Z`,
`Q_Z[F, ζ] ⊗ I_ℓ(σ) ∝ X^{c̃_X+ẽ_X} Z^{ẽ_Z} Enc(ρ ⊗ |0^{K'}⟩⟨0^{K'}|) Enc† (Z†)^{ẽ'_Z} (X†)^{c̃'_X+ẽ'_X}`
for some `c̃_X, c̃'_X ∈ C_Z` and `ẽ_X, ẽ'_X, ẽ_Z, ẽ'_Z ∈ F_q^N` with
`|c̃_X − C_X^⊥| ≤ 2|e_X| + 4µun(1 + un²) λ_run`, `|c̃'_X − C_X^⊥| ≤ 2|e'_X| + 4µun(1 + un²) λ_run`,
`|ẽ_X|, |ẽ'_X| ≤ 4µun(1 + un²) λ_run` and `|ẽ_Z − e_Z|, |ẽ'_Z − e'_Z| ≤ 2n(1 + un²) λ_run`.
The Paulis act on the qudits `N` only (the identity on the external system `[ℓ]`), and `∝` allows
the factor `0`. -/
theorem claim_5_3 (η : ℝ) (hη : 0 < η) (hfill : HasFillingBound η)
    {F : Type} [Field F] [Fintype F] [DecidableEq F]
    (u n d : ℕ) (hu : 1 ≤ u) (hn : 1 ≤ n) (hd : 1 ≤ d) (k : Fin u → ℕ)
    (Ci : ∀ i, EncodedCode F (Fin n) (Fin (k i)) Empty)
    (hCiX : ∀ i, (d : ℕ∞) ≤ AdvFTQC.Codes.codeDistance (Ci i).CX)
    (hCiZ : ∀ i, (d : ℕ∞) ≤ AdvFTQC.Codes.codeDistance (Ci i).CZ)
    {K' : Type} [Fintype K'] [DecidableEq K']
    (C : EncodedCode F (Fin u → Fin n) (∀ i, Fin (k i)) K') (hC : IsProductEncoding Ci C)
    (lamRun : ℝ) (hRun : 0 ≤ lamRun)
    (m : Fin u → ℕ) (HZ : ∀ i, Matrix (Fin (m i)) (Fin n) F)
    (hHrank : ∀ i, (HZ i).rank = m i)
    (hHker : ∀ i, LinearMap.ker (HZ i).mulVecLin = (Ci i).CZ)
    (dec : (SyndQ u n m → F) → (DataQ u n → F))
    (hdec : IsSyndromeDecoder
      (AdvFTQC.Codes.productParityCheck (R := fun i => Fin (m i)) (N := fun _ => Fin n) HZ) (dual C.CX) dec)
    (ℓ : ℕ) (ρ : AdvFTQC.Gadgets.Op F ((∀ i, Fin (k i)) ⊕ Fin ℓ))
    (gX g'X : DataQ u n → F) (hg : gX ∈ dual C.CX) (hg' : g'X ∈ dual C.CX)
    (eX e'X eZ e'Z : DataQ u n → F)
    (Fa : Fin (3 + ∑ i, n * m i) → AdvFTQC.Gadgets.SupOp F (ECQ u n m) (ECQ u n m))
    (hFP : IsPauliFault Fa)
    (hFa : IsAvoidingFault (badPow (atLeast (allSubsets (ECQ u n m)) lamRun) _) Fa)
    (ζ : ECPost (F := F) u n m → ℂ) :
    ∃ cX c'X : DataQ u n → F, cX ∈ C.CZ ∧ c'X ∈ C.CZ ∧
    ∃ eX' e'X' eZ' e'Z' : DataQ u n → F, ∃ c : ℂ,
      (errCorrCircuit false HZ dec).corruptedRun Fa ζ (Fin ℓ)
          (AdvFTQC.Gadgets.pauli (Sum.elim (gX + eX) 0) (Sum.elim eZ 0) *
            (⟨C, Set.univ, ∅⟩ : DecoratedCode F _ _ _).encodeExt (Fin ℓ) ρ
              (AdvFTQC.Gadgets.initState (fun _ => false)) *
            (AdvFTQC.Gadgets.pauli (Sum.elim (g'X + e'X) 0) (Sum.elim e'Z 0))ᴴ) =
        c • (AdvFTQC.Gadgets.pauli (Sum.elim (cX + eX') 0) (Sum.elim eZ' 0) *
            (⟨C, Set.univ, ∅⟩ : DecoratedCode F _ _ _).encodeExt (Fin ℓ) ρ
              (AdvFTQC.Gadgets.initState (fun _ => false)) *
            (AdvFTQC.Gadgets.pauli (Sum.elim (c'X + e'X') 0) (Sum.elim e'Z' 0))ᴴ) ∧
      (distToCode cX (dual C.CX) : ℝ) ≤
        2 * hammingNorm eX + 4 * fillingConst η u n d * u * n * (1 + u * n ^ 2) * lamRun ∧
      (distToCode c'X (dual C.CX) : ℝ) ≤
        2 * hammingNorm e'X + 4 * fillingConst η u n d * u * n * (1 + u * n ^ 2) * lamRun ∧
      (hammingNorm eX' : ℝ) ≤ 4 * fillingConst η u n d * u * n * (1 + u * n ^ 2) * lamRun ∧
      (hammingNorm e'X' : ℝ) ≤ 4 * fillingConst η u n d * u * n * (1 + u * n ^ 2) * lamRun ∧
      (hammingNorm (eZ' - eZ) : ℝ) ≤ 2 * n * (1 + u * n ^ 2) * lamRun ∧
      (hammingNorm (e'Z' - e'Z) : ℝ) ≤ 2 * n * (1 + u * n ^ 2) * lamRun := by sorry

end AdvFTQC.ErrorCorrection
