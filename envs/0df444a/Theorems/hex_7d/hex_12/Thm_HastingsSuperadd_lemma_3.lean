-- Prove2me | Theorems.hex_7d.hex_12.Thm_HastingsSuperadd_lemma_3
-- name    : HastingsSuperadd.lemma_3
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T06:31:30.583897+00:00
-- url     : https://prove2.me/theorems/7d12830e-7c34-520e-bc74-bcf87c19fc2e
-- title:
--   Lemma 3 — for a suitable $c_{MM}$, $Q\to0$ for large $D$ and $N/D$
-- statement:
--   Let $Q(c_{MM},D,N)$ be the probability that the random channel $E^C$ has $P_{E^C}<1/2$. Here $U_i$ are independent Haar unitaries, the amplitudes $l_i$ are independent with law (15), and $P_{E^C}$ is the probability that $E^C(|\chi\rangle\langle\chi|)$ is close to maximally mixed for a Haar-random $\chi\in\mathbb C^N$.
--
--   There is $c_{MM}>0$ such that for every $\varepsilon>0$ there are $D_0$ and $K_0$ with
--   $$Q(c_{MM},D,N)<\varepsilon\qquad\text{for all }D\ge D_0\text{ and all }N>D\text{ with }N\ge K_0D .$$
--
--   Differences from the source:
--   - reading: for an appropriate choice of c_MM, Q can be made arbitrarily close to zero → ∃ c_MM > 0, ∀ ε > 0, … Q < ε (one c_MM for every ε); reason: the proof's bound exp[O(D²) ln N − D² c_MM² ln N/2] tends to 0 for one fixed large c_MM; the weaker reading (c_MM depending on ε) is kept in the source inventory
--   - reading: for all sufficiently large D and N/D → ∃ D₀ ∈ ℕ, K₀ ∈ ℝ such that the bound holds for all D ≥ D₀ and all N with N > D and N ≥ K₀·D; reason: 'N/D sufficiently large' is N/D ≥ K₀; N > D is required by the definition (35), whose threshold has N − D in the denominator
--   - encoding: P_{E^C}: probability over a randomly chosen |χ⟩; Q: probability over (U_i, l_i) → χ = first column of a Haar unitary (published haarU); P_{E^C} and Q as ENNReal measures; 'close to maximally mixed' bounds the eigenvalues of the Hermitian matrix E^C(|χ⟩⟨χ|), N − D the real difference; reason: the first column of a Haar unitary is uniform on the unit sphere of C^N; the events are closed resp. measurable, and an upper bound on Q via Lean's outer measure is at least as strong as on the measure
--   - encoding: U_i independent Haar on U(N); l_i ≥ 0 independent with density ∝ l^{2N−1} exp(−NDl²), ∫ = 1; P_i = l_i²/L² → channelLaw N D = (Π Haar) ⊗ (Π ν_{N,D}) with the published haarU and ν_{N,D} = density l^{2N−1}exp(−NDl²)·1_{l≥0} divided by its integral over (0, ∞); weights l i = l_i²/Σ l_j² (= 0 when L = 0); reason: the same product law; L = 0 has probability zero, so the x/0 = 0 value at L = 0 changes no probability
--   - encoding: unitaries U_1, …, U_D ∈ U(N), indices i = 1, …, D, input space C^N → U : Fin D → Matrix.unitaryGroup (Fin N) ℂ, amplitudes l : Fin D → ℝ, input space Fin N → ℂ; reason: index base 0 instead of 1; same objects
-- source:
--   M. B. Hastings, Superadditivity of communication capacity using entangled inputs, arXiv:0809.3972v4, Lemma 3, p. 7

import Mathlib
import Definitions.hex_81.hex_9d.Def_HastingsSuperadd_ConjChannel
import Definitions.hex_19.hex_6f.Def_HastingsSuperadd_RandomChannel
import Definitions.hex_d3.hex_42.Def_HastingsSuperadd_NearMaxMixed

namespace HastingsSuperadd

/-- Lemma 3 (arXiv:0809.3972v4, p. 7): for an appropriate choice of `c_MM`, the probability `Q`
(over Haar `Uᵢ` and amplitudes `lᵢ` of Eq. (15)) that `P_{E^C} < 1/2` can be made arbitrarily close
to zero for all sufficiently large `D` and `N/D`: there is `c_MM > 0` such that for every `ε > 0`
there are `D₀` and `K₀` with `Q(c_MM, D, N) < ε` whenever `D ≥ D₀`, `N > D` and `N ≥ K₀ D`. -/
theorem lemma_3 :
    ∃ cMM : ℝ, 0 < cMM ∧ ∀ ε : ℝ, 0 < ε → ∃ D₀ : ℕ, ∃ K₀ : ℝ, ∀ D : ℕ, D₀ ≤ D →
      ∀ N : ℕ, D < N → K₀ * D ≤ N → probBadChannel cMM N D < ENNReal.ofReal ε := by sorry

end HastingsSuperadd
