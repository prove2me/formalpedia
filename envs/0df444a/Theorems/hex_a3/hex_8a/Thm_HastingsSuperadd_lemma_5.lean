-- Prove2me | Theorems.hex_a3.hex_8a.Thm_HastingsSuperadd_lemma_5
-- name    : HastingsSuperadd.lemma_5
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T06:30:56.96164+00:00
-- url     : https://prove2.me/theorems/a38ad4ea-68ca-5092-8396-ec0967844a73
-- title:
--   Lemma 5 — $\Pr[H^{\min}(E^C)<\ln D-\delta S^{\max}]<1$ for large $N$
-- statement:
--   Let the unitaries $U_1,\dots,U_D$ be independent and Haar distributed on $U(N)$, and let the amplitudes $l_i$ be independent with law (15). Let $E^C$ be the conjugate channel (19).
--
--   There are a constant $c_1$ and a polynomial $p_1$ with the following property. For every $D\ge1$ there is $N_0$, depending on $D$, such that for all $N\ge N_0$
--   $$\Pr\big[H^{\min}(E^C)<\ln D-\delta S^{\max}\big]<1,\qquad \delta S^{\max}=\frac{c_1}{D}+p_1(D)\sqrt{\frac{\ln N}{N}} .$$
--
--   Differences from the source:
--   - reading: δS^max = c_1/D + p_1(D) O(sqrt(ln(N)/N)), c_1 a constant, p_1(D) = poly(D), 'for appropriate choice of c_1 and p_1' → deltaSmax c₁ p₁ D N = c₁/D + p₁(D)·sqrt(ln N/N) with ∃ c₁ ∈ ℝ, ∃ p₁ ∈ ℝ[X] chosen before D; reason: enlarging δS^max only shrinks the event, so ∃ p₁ absorbs every O-constant; c₁ and p₁ must precede D, or c₁ ≥ D ln D would make the event empty
--   - reading: no lower bound on D is printed in Lemma 5 → every D ≥ 1; reason: the lemma is stated for given D; D ≥ 1 is the paper's standing range of D
--   - encoding: the probability that H^min(E^C) < ln(D) − δS^max is less than one → channelLaw N D {ω | minOutputEntropy (conjChannel ω.2 ω.1) < log D − deltaSmax c₁ p₁ D N} < 1; reason: Lean evaluates a non-measurable set by outer measure, which is ≥ the probability of any measurable version, so the bound is not weakened; the event is measurable anyway
--   - encoding: U_i independent Haar on U(N); l_i ≥ 0 independent with density ∝ l^{2N−1} exp(−NDl²), ∫ = 1; P_i = l_i²/L² → channelLaw N D = (Π Haar) ⊗ (Π ν_{N,D}) with the published haarU and ν_{N,D} = density l^{2N−1}exp(−NDl²)·1_{l≥0} divided by its integral over (0, ∞); weights l i = l_i²/Σ l_j² (= 0 when L = 0); reason: the same product law; L = 0 has probability zero, so the x/0 = 0 value at L = 0 changes no probability
--   - encoding: H(ρ) = −Tr ρ ln ρ and H^min(Φ) = min over pure input states |ψ⟩ of H(Φ(|ψ⟩⟨ψ|)) → vnEntropy ρ = Σᵢ −pᵢ ln pᵢ over the eigenvalues of the Hermitian matrix ρ (0 on non-Hermitian matrices); minOutputEntropy Φ = sInf of vnEntropy(Φ(|ψ⟩⟨ψ|)) over all ψ with Σₐ |ψₐ|² = 1; reason: channel outputs are Hermitian; for N ≥ 1 the set is nonempty, bounded below by 0 and the infimum is attained (compact sphere, continuous map), so sInf is the printed min
--   - encoding: unitaries U_1, …, U_D ∈ U(N), indices i = 1, …, D, input space C^N → U : Fin D → Matrix.unitaryGroup (Fin N) ℂ, amplitudes l : Fin D → ℝ, input space Fin N → ℂ; reason: index base 0 instead of 1; same objects
-- source:
--   M. B. Hastings, Superadditivity of communication capacity using entangled inputs, arXiv:0809.3972v4, Lemma 5, p. 9 (δS^max: Eq. (22), p. 4)

import Mathlib
import Definitions.hex_4e.hex_eb.Def_HastingsSuperadd_Entropy
import Definitions.hex_81.hex_9d.Def_HastingsSuperadd_ConjChannel
import Definitions.hex_19.hex_6f.Def_HastingsSuperadd_RandomChannel
import Definitions.hex_e9.hex_df.Def_HastingsSuperadd_deltaSmax

namespace HastingsSuperadd

/-- Lemma 5 (arXiv:0809.3972v4, p. 9): with the `Uᵢ` Haar-random and the `lᵢ` random as in
Eq. (15), the probability that `H^min(E^C) < ln D − δS^max` is less than one for sufficiently large
`N`, for an appropriate choice of `c₁` and `p₁`, where `δS^max = c₁/D + p₁(D) √(ln N/N)`
(Eq. (22)); `c₁` and `p₁` are chosen first, and the `N` required depends on `D`. -/
theorem lemma_5 :
    ∃ c₁ : ℝ, ∃ p₁ : Polynomial ℝ, ∀ D : ℕ, 1 ≤ D → ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
      channelLaw N D {ω : Sample N D |
        minOutputEntropy (conjChannel ω.2 ω.1) < Real.log D - deltaSmax c₁ p₁ D N} < 1 := by sorry

end HastingsSuperadd
