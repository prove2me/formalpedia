-- Prove2me | Theorems.hex_80.hex_dd.Thm_HastingsSuperadd_lemma_1
-- name    : HastingsSuperadd.lemma_1
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T06:30:33.477995+00:00
-- url     : https://prove2.me/theorems/80dd825f-be3e-585f-9689-a48e47a18635
-- title:
--   Lemma 1 — $H^{\min}(E\otimes\bar E)\le\frac1D\ln D+\frac{D-1}D\ln D^2=2\ln D-\frac1D\ln D$
-- statement:
--   Let $D,N$ be positive integers, $U_1,\dots,U_D\in U(N)$ unitaries and $(P_1,\dots,P_D)$ a probability vector; the paper's weights $P_i=l_i^2/L^2$ are one such vector. Let $E(\rho)=\sum_iP_iU_i^\dagger\rho U_i$ and $\bar E(\rho)=\sum_iP_i\bar U_i^\dagger\rho\bar U_i$. Then the minimum output entropy of $E\otimes\bar E$ on $\mathbb C^N\otimes\mathbb C^N$, minimized over all unit vectors including entangled ones, satisfies
--   $$H^{\min}(E\otimes\bar E)\le\frac1D\ln D+\frac{D-1}{D}\ln(D^2)=2\ln D-\frac1D\ln D .$$
--
--   Differences from the source:
--   - generalization: P_i = l_i²/L² with l_i ≥ 0 and L > 0 → every probability vector P (P_i ≥ 0, Σ P_i = 1); reason: l_i²/L² is a probability vector whenever L > 0; the proof (Cauchy–Schwarz P_same ≥ 1/D and the entropy bound (28)) uses only P_i ≥ 0 and Σ P_i = 1
--   - encoding: any D and N (positive integers) → every N, D : ℕ; reason: D = 0 admits no probability vector (vacuous); at N = 0 there is no unit vector and sInf ∅ = 0 ≤ the bound; the positive cases are the paper's
--   - encoding: the product channel E ⊗ Ē on C^N ⊗ C^N → published ShorEBAdditivity.tensorChannel (E, Ē) on Fin N × Fin N, Σ X_{(i,k),(j,l)} E(E_ij) ⊗ Ē(E_kl); reason: for linear maps this is the unique linear map with (E ⊗ Ē)(X ⊗ Y) = E(X) ⊗ Ē(Y); H^min ranges over all unit vectors of the product space, entangled ones included
--   - encoding: H(ρ) = −Tr ρ ln ρ and H^min(Φ) = min over pure input states |ψ⟩ of H(Φ(|ψ⟩⟨ψ|)) → vnEntropy ρ = Σᵢ −pᵢ ln pᵢ over the eigenvalues of the Hermitian matrix ρ (0 on non-Hermitian matrices); minOutputEntropy Φ = sInf of vnEntropy(Φ(|ψ⟩⟨ψ|)) over all ψ with Σₐ |ψₐ|² = 1; reason: channel outputs are Hermitian; for N ≥ 1 the set is nonempty, bounded below by 0 and the infimum is attained (compact sphere, continuous map), so sInf is the printed min
--   - encoding: unitaries U_1, …, U_D ∈ U(N), indices i = 1, …, D, input space C^N → U : Fin D → Matrix.unitaryGroup (Fin N) ℂ, amplitudes l : Fin D → ℝ, input space Fin N → ℂ; reason: index base 0 instead of 1; same objects
-- source:
--   M. B. Hastings, Superadditivity of communication capacity using entangled inputs, arXiv:0809.3972v4, Lemma 1, p. 4, Eq. (23)

import Mathlib
import Definitions.hex_17.hex_dd.Def_ShorEBAdditivity_tensorChannel
import Definitions.hex_4e.hex_eb.Def_HastingsSuperadd_Entropy
import Definitions.hex_f2.hex_04.Def_HastingsSuperadd_Channels

namespace HastingsSuperadd

/-- Lemma 1 (arXiv:0809.3972v4, p. 4, Eq. (23)): for any `D` and `N`, every family of unitaries
`U₁, …, U_D ∈ U(N)` and every probability vector `(P₁, …, P_D)` (in particular `Pᵢ = lᵢ²/L²`),
`H^min(E ⊗ Ē) ≤ (1/D) ln D + ((D − 1)/D) ln(D²) = 2 ln D − (1/D) ln D`, where `E ⊗ Ē` acts on
`ℂ^N ⊗ ℂ^N` and the minimum runs over all (entangled) unit vectors. -/
theorem lemma_1 (N D : ℕ) (P : Fin D → ℝ) (hP_nonneg : ∀ i, 0 ≤ P i) (hP_sum : ∑ i, P i = 1)
    (U : Fin D → Matrix.unitaryGroup (Fin N) ℂ) :
    minOutputEntropy (ShorEBAdditivity.tensorChannel (channelE P U) (channelEbar P U)) ≤
        1 / (D : ℝ) * Real.log D + ((D : ℝ) - 1) / D * Real.log ((D : ℝ) ^ 2) ∧
      1 / (D : ℝ) * Real.log D + ((D : ℝ) - 1) / D * Real.log ((D : ℝ) ^ 2) =
        2 * Real.log D - 1 / (D : ℝ) * Real.log D := by sorry

end HastingsSuperadd
