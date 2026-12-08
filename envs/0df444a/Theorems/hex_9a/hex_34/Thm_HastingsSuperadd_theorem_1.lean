-- Prove2me | Theorems.hex_9a.hex_34.Thm_HastingsSuperadd_theorem_1
-- name    : HastingsSuperadd.theorem_1
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T06:31:08.305006+00:00
-- url     : https://prove2.me/theorems/9a3451d9-3535-5fc9-9a69-eb05647f6607
-- title:
--   Theorem 1 — violation of additivity of minimum output entropy: $H^{\min}(E\otimes\bar E)<H^{\min}(E)+H^{\min}(\bar E)=2H^{\min}(E)$ with non-zero probability
-- statement:
--   Let $U_1,\dots,U_D$ be independent Haar-random $N\times N$ unitaries. Let $l_1,\dots,l_D$ be independent of them and of each other, each with density proportional to $l^{2N-1}e^{-NDl^2}$ on $[0,\infty)$. Set $P_i=l_i^2/L^2$ with $L^2=\sum_il_i^2$, and define
--   $$E(\rho)=\sum_iP_iU_i^\dagger\rho U_i,\qquad\bar E(\rho)=\sum_iP_i\bar U_i^\dagger\rho\bar U_i .$$
--
--   There is $D_0$ such that for every $D\ge D_0$ there is $N_0$, depending on $D$, such that for every $N\ge N_0$ the following hold.
--
--   1. With non-zero probability,
--   $$H^{\min}(E\otimes\bar E)<H^{\min}(E)+H^{\min}(\bar E),$$
--   where $H^{\min}$ is in nats and for $E\otimes\bar E$ it is minimized over all, including entangled, unit vectors of $\mathbb C^N\otimes\mathbb C^N$.
--   2. For every realization, $H^{\min}(E)+H^{\min}(\bar E)=2H^{\min}(E)$.
--
--   Differences from the source:
--   - encoding: there is a non-zero probability that the random choice gives a channel E with H^min(E ⊗ Ē) < H^min(E) + H^min(Ē) → ∃ S measurable with 0 < channelLaw N D S and the strict inequality at every realization in S; reason: the event is measurable (H^min is continuous in (U, l) on {L > 0}), so this is its probability being positive; stating it through a measurable subset keeps Lean's outer measure from carrying the claim
--   - generalization: H^min(E) + H^min(Ē) = 2H^min(E) for the channel E produced by the random choice → the identity for every realization ω of (U, l); reason: ψ ↦ ψ̄ maps the output of Ē on |ψ̄⟩ to the complex conjugate of the output of E on |ψ⟩, which has the same spectrum, so H^min(Ē) = H^min(E) for every realization; it specializes to the channels of the event
--   - encoding: U_i independent Haar on U(N); l_i ≥ 0 independent with density ∝ l^{2N−1} exp(−NDl²), ∫ = 1; P_i = l_i²/L² → channelLaw N D = (Π Haar) ⊗ (Π ν_{N,D}) with the published haarU and ν_{N,D} = density l^{2N−1}exp(−NDl²)·1_{l≥0} divided by its integral over (0, ∞); weights l i = l_i²/Σ l_j² (= 0 when L = 0); reason: the same product law; L = 0 has probability zero, so the x/0 = 0 value at L = 0 changes no probability
--   - encoding: the product channel E ⊗ Ē on C^N ⊗ C^N → published ShorEBAdditivity.tensorChannel (E, Ē) on Fin N × Fin N, Σ X_{(i,k),(j,l)} E(E_ij) ⊗ Ē(E_kl); reason: for linear maps this is the unique linear map with (E ⊗ Ē)(X ⊗ Y) = E(X) ⊗ Ē(Y); H^min ranges over all unit vectors of the product space, entangled ones included
--   - encoding: H(ρ) = −Tr ρ ln ρ and H^min(Φ) = min over pure input states |ψ⟩ of H(Φ(|ψ⟩⟨ψ|)) → vnEntropy ρ = Σᵢ −pᵢ ln pᵢ over the eigenvalues of the Hermitian matrix ρ (0 on non-Hermitian matrices); minOutputEntropy Φ = sInf of vnEntropy(Φ(|ψ⟩⟨ψ|)) over all ψ with Σₐ |ψₐ|² = 1; reason: channel outputs are Hermitian; for N ≥ 1 the set is nonempty, bounded below by 0 and the infimum is attained (compact sphere, continuous map), so sInf is the printed min
--   - encoding: unitaries U_1, …, U_D ∈ U(N), indices i = 1, …, D, input space C^N → U : Fin D → Matrix.unitaryGroup (Fin N) ℂ, amplitudes l : Fin D → ℝ, input space Fin N → ℂ; reason: index base 0 instead of 1; same objects
-- source:
--   M. B. Hastings, Superadditivity of communication capacity using entangled inputs, arXiv:0809.3972v4, Theorem 1, p. 2, Eq. (8)

import Mathlib
import Definitions.hex_17.hex_dd.Def_ShorEBAdditivity_tensorChannel
import Definitions.hex_4e.hex_eb.Def_HastingsSuperadd_Entropy
import Definitions.hex_f2.hex_04.Def_HastingsSuperadd_Channels
import Definitions.hex_19.hex_6f.Def_HastingsSuperadd_RandomChannel

namespace HastingsSuperadd

/-- Theorem 1 (arXiv:0809.3972v4, p. 2, Eq. (8)): for sufficiently large `D`, for sufficiently
large `N` (depending on `D`), a random choice of `U₁, …, U_D` from the Haar measure on `U(N)` and of
the weights `Pᵢ = lᵢ²/L²` (amplitudes `lᵢ` as in Eq. (15)) gives, with non-zero probability, a
channel `E` with `H^min(E ⊗ Ē) < H^min(E) + H^min(Ē)`; and `H^min(E) + H^min(Ē) = 2 H^min(E)`.
Non-zero probability is stated through a measurable event of positive probability on which the
strict inequality holds. -/
theorem theorem_1 :
    ∃ D₀ : ℕ, ∀ D : ℕ, D₀ ≤ D → ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
      (∃ S : Set (Sample N D), MeasurableSet S ∧ 0 < channelLaw N D S ∧
        ∀ ω ∈ S,
          minOutputEntropy (ShorEBAdditivity.tensorChannel (channelE (weights ω.2) ω.1)
              (channelEbar (weights ω.2) ω.1)) <
            minOutputEntropy (channelE (weights ω.2) ω.1) +
              minOutputEntropy (channelEbar (weights ω.2) ω.1)) ∧
      ∀ ω : Sample N D,
        minOutputEntropy (channelE (weights ω.2) ω.1) +
            minOutputEntropy (channelEbar (weights ω.2) ω.1) =
          2 * minOutputEntropy (channelE (weights ω.2) ω.1) := by sorry

end HastingsSuperadd
