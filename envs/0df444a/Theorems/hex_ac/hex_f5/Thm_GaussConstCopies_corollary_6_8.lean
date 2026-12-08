-- Prove2me | Theorems.hex_ac.hex_f5.Thm_GaussConstCopies_corollary_6_8
-- name    : GaussConstCopies.corollary_6_8
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T08:59:41.311765+00:00
-- url     : https://prove2.me/theorems/acf5ee6d-eaea-5d84-89cd-42b1ef8ffc11
-- title:
--   Corollary 6.8 — bosonic tests for $G_m$, $G^0_m$, $C_m$ with $\lceil C\varepsilon^{-2}\ln(1/\delta)\rceil$ rounds, $C=48,8,4$
-- statement:
--   Let $\varepsilon,\delta\in(0,1)$ and let $m$ be any number of bosonic modes. Consider three tests, each of the form $E=A^{\otimes n}$ (accept iff every one of $n$ rounds accepts):
--
--   1. for $G=G_m$ (Gaussian states, arbitrary mean): $n=\lceil48\varepsilon^{-2}\ln(1/\delta)\rceil$ rounds of the four-copy test $P$, which uses $4n$ copies, four at a time;
--   2. for $G=G^0_m$ (mean-zero Gaussian states): $n=\lceil8\varepsilon^{-2}\ln(1/\delta)\rceil$ rounds of the two-copy test $P_0$, which uses $2n$ copies, two at a time;
--   3. for $G=C_m$ (coherent states): $n=\lceil4\varepsilon^{-2}\ln(1/\delta)\rceil$ rounds of the two-copy test $Q$, which uses $2n$ copies, two at a time.
--
--   In each case:
--
--   - $E$ is a test, $0\le E\le I$;
--   - $E$ accepts every $\psi\in G$ with probability $1$;
--   - $E$ accepts every pure state with $F_G(\psi)^2\le1-\varepsilon^2$ with probability at most $\delta$.
--
--   Differences from the source:
--   - reading: there exists a test that uses O(ε⁻² log(1/δ)) copies → the paper's tests E = A^{⊗n} with A = P (n = ⌈48 ε⁻² ln(1/δ)⌉), A = P₀ (n = ⌈8 ε⁻² ln(1/δ)⌉), A = Q (n = ⌈4 ε⁻² ln(1/δ)⌉); reason: the explicit test and round count of the proof (Corollary 5.3's proof, p. 12; Corollary 6.8 'by the same argument', p. 17), natural log; this implies the O(·) claim
--   - encoding: repeat the measurement on fresh blocks and accept iff every round accepts → any E with IsTensorPowOp A n E, i.e. E = A^{⊗n} on ℓ²(Fin n → block), with input ψ^{⊗kn} = (ψ^{⊗k})^{⊗n}; reason: the acceptance operator of n independent rounds is A^{⊗n}; the identity on elementary tensors determines it
--   - encoding: bosonic H_m = L²(ℝ^m) ≅ F_∨(ℂ^m) → Fock model ℓ²(ℕ^m), ladder operators acting on coefficient functions; reason: the Hermite-basis unitary of p. 12; nothing is truncated
--   - encoding: G_m = {ψ ∝ D_r U_S|0⟩} (equivalently ψ(x) = exp(polynomial of degree 2)) → Gb m: unit ψ with (Σ_k (S_jk + i S_{m+j,k}) R_k + γ_j) ψ = 0 for all j, some S ∈ Sp(2m) and γ ∈ ℂ^m; reason: D_r U_S|0⟩ is the ray annihilated by the transformed annihilators D_r U_S a_j U_S† D_r†; as (S, r) range over Sp(2m) × ℝ^{2m} these are exactly the stated operators
--   - encoding: G⁰_m = {ψ ∝ U_S|0⟩} → Gb0 m: unit ψ with Σ_k (S_jk + i S_{m+j,k}) R_k ψ = 0 for all j, some S ∈ Sp(2m); reason: U_S†|0⟩ is the ray annihilated by U_S† a_j U_S = Σ_k (S_jk + i S_{m+j,k}) R_k/√2 (p. 12: U_S† R U_S = S R)
--   - encoding: C_m = {D_r|0⟩} → Coh m: e^{iθ} times the coefficients ∏_j e^{−|α_j|²/2} α_j^{n_j}/√(n_j!), α ∈ ℂ^m; reason: the Fock coefficients of the coherent states, with the global phases a pure state carries
--   - encoding: ker Λ for the closed operator Λ (domain: graph-norm closure of finite Fock combinations, p. 13) → kerLamB m = {Ψ ∈ ℓ²(ℕ^m × ℕ^m) : ΛΨ = 0 coefficientwise}; reason: Λ preserves total particle number; its closure is the direct sum of the finite sector blocks with maximal domain, whose kernel is exactly this set
--   - encoding: U_{π/4} of Eq. (6.1), (U_θΨ)(x, y) = Ψ(cos θ x + sin θ y, −sin θ x + cos θ y) → IsRot m (π/4) U: U(|α⟩⊗|β⟩) = |cos θ α − sin θ β⟩ ⊗ |sin θ α + cos θ β⟩ for all coherent α, β ∈ ℂ^m; reason: substituting the coherent wave functions into Eq. (6.1) gives this identity; coherent product states are total, so it determines U
--   - encoding: U^{⊗2}, P_{0,24} (P₀ on copies 2 and 4) and I ⊗ |0⟩⟨0| → the fields of BosonTests m, each characterized by its action on elementary tensors; reason: each identity determines the bounded operator uniquely, and the Hilbert-space tensor-product operator satisfies it
--   - encoding: pure states ψ ∈ P(H) → unit vectors ψ (‖ψ‖ = 1); reason: every quantity in the statement is invariant under a global phase, so it depends only on the ray
-- source:
--   Briët, Castro-Silva, Walter, Witteveen, arXiv:2610.06794v2, Corollary 6.8, p. 17

import Definitions.hex_23.hex_f5.Def_GaussConstCopies_Boson
import Definitions.hex_9f.hex_da.Def_GaussConstCopies_TwoCopyTest

namespace GaussConstCopies

/-- **Corollary 6.8** (arXiv:2610.06794v2, Corollary 6.8, p. 17). Let `ε, δ ∈ (0, 1)` and `m` be any
number of bosonic modes. For each of
(i) `G = G_m`: `n = ⌈48 ε⁻² ln(1/δ)⌉` rounds of the four-copy test `P` (`4n` copies, four at a time);
(ii) `G = G⁰_m`: `n = ⌈8 ε⁻² ln(1/δ)⌉` rounds of the two-copy test `P₀` (`2n` copies, two at a time);
(iii) `G = C_m`: `n = ⌈4 ε⁻² ln(1/δ)⌉` rounds of the two-copy test `Q` (`2n` copies, two at a time),
the test `E = A^{⊗n}` (accept iff every round accepts) always accepts `ψ ∈ G` and accepts with
probability at most `δ` every pure state with `F_G(ψ)² ≤ 1 − ε²`. -/
theorem corollary_6_8 (m : ℕ) (ε δ : ℝ) (hε0 : 0 < ε) (hε1 : ε < 1) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (D : BosonTests m) :
    (∀ n : ℕ, n = ⌈48 / ε ^ 2 * Real.log (1 / δ)⌉₊ →
      ∀ E : Ell2 (Fin n → (FockIdx m × FockIdx m) × (FockIdx m × FockIdx m)) →L[ℂ]
        Ell2 (Fin n → (FockIdx m × FockIdx m) × (FockIdx m × FockIdx m)),
      IsTensorPowOp (PFour D) n E →
        IsTest E ∧ (∀ ψ ∈ Gb m, acc E (tpow n (tpow4 ψ)) = 1) ∧
          ∀ ψ : FockB m, ‖ψ‖ = 1 → fid (Gb m) ψ ^ 2 ≤ 1 - ε ^ 2 →
            acc E (tpow n (tpow4 ψ)) ≤ δ) ∧
    (∀ n : ℕ, n = ⌈8 / ε ^ 2 * Real.log (1 / δ)⌉₊ →
      ∀ E : Ell2 (Fin n → FockIdx m × FockIdx m) →L[ℂ] Ell2 (Fin n → FockIdx m × FockIdx m),
      IsTensorPowOp (P0 m) n E →
        IsTest E ∧ (∀ ψ ∈ Gb0 m, acc E (tpow n (tensorVec ψ ψ)) = 1) ∧
          ∀ ψ : FockB m, ‖ψ‖ = 1 → fid (Gb0 m) ψ ^ 2 ≤ 1 - ε ^ 2 →
            acc E (tpow n (tensorVec ψ ψ)) ≤ δ) ∧
    (∀ n : ℕ, n = ⌈4 / ε ^ 2 * Real.log (1 / δ)⌉₊ →
      ∀ E : Ell2 (Fin n → FockIdx m × FockIdx m) →L[ℂ] Ell2 (Fin n → FockIdx m × FockIdx m),
      IsTensorPowOp (QCoh D) n E →
        IsTest E ∧ (∀ ψ ∈ Coh m, acc E (tpow n (tensorVec ψ ψ)) = 1) ∧
          ∀ ψ : FockB m, ‖ψ‖ = 1 → fid (Coh m) ψ ^ 2 ≤ 1 - ε ^ 2 →
            acc E (tpow n (tensorVec ψ ψ)) ≤ δ) := by sorry

end GaussConstCopies
