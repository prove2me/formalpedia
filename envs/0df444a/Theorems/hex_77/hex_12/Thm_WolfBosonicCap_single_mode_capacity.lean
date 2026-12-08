-- Prove2me | Theorems.hex_77.hex_12.Thm_WolfBosonicCap_single_mode_capacity
-- name    : WolfBosonicCap.single_mode_capacity
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T07:27:31.047157+00:00
-- url     : https://prove2.me/theorems/77127a6c-13e4-5b18-b398-21c2aee12133
-- title:
--   Single-mode channels with $N_S=N_E=1$: $X\sigma X^T\sigma^T=\det X\,\mathbb 1$, $T$ or $T_c$ degradable, $Q(T)$ by Eq. (12) with $\eta=\det X$
-- statement:
--   Let $N_S=N_E=1$.
--
--   1. Every real $2\times2$ matrix satisfies $X\sigma X^T\sigma^T=(\det X)\,\mathbb 1$.
--   2. If $T$ is the Gaussian channel of a symplectic dilation $S=\begin{pmatrix}A&B\\C&D\end{pmatrix}$ with non-singular blocks and vacuum environment ($X=D$, $Y=CC^T$), then $T$ is degradable or anti-degradable.
--   3. For every such dilation, singular blocks included,
--   $$Q(T)=\max\{0,\log_2|\det X|-\log_2|1-\det X|\},$$
--   which is $+\infty$ if $\det X=1$ and $0$ if $\det X=0$.
--
--   Differences from the source:
--   - encoding: N bosonic modes with canonical operators R, density operators and channels on L²(ℝ^N) → Fock-basis arrays on ℓ²(M → ℕ) for a finite mode type M; trace class, density operators and channels (CPTP on trace class, all finite amplifications) from the published Dependency50.P33; W_ξ = e^{iξ·R} as the product of the published Fock displacement matrices (Dependency50.P39); reason: unitarily equivalent model (Hermite functions); no cutoff; the same instances
--   - encoding: Q(T) = lim_n (1/n) sup_ρ J(ρ, T^{⊗n}) (Eq. (7)), possibly +∞ → qCap T = ⨆_{n ≥ 1} (1/n) ⨆_ρ J(ρ, T^{⊗n}) in EReal, T^{⊗n} a chosen channel with T^{⊗n}(⊗ρᵢ) = ⊗T(ρᵢ); reason: a_n = sup_ρ J(ρ, T^{⊗n}) ≥ 0 is superadditive (product inputs), so by Fekete's lemma the limit exists in [0, ∞] and equals sup_n a_n/n; the tensor power is unique on trace class
--   - reading: sup over all input states ρ in Eq. (7) → sup over input density operators with finite second moments (χ_ρ of class C²); reason: the class on which the paper's covariance-matrix arguments operate and the entropies of Gaussian-channel outputs are finite; one domain for every item (planning reading, BRIEF repair of Eq. (11))
--   - encoding: J(ρ, T) = S(T(ρ)) − S((T ⊗ id)(ψ)), ψ a purification (Eq. (8)), log base 2 → cohInfo ρ T = (I(ρ, T) − S(ρ))/ln 2 with the published mutual information I(ρ, T) = D((T⊗id)(ψ) ‖ T(ρ) ⊗ ρ_R) and entropy (Frontier18.P01, nats); reason: equal to the printed difference whenever the entropies are finite (I = S(T(ρ)) + S(ρ) − S((T⊗id)ψ)); finite for every input of finite entropy (I ≤ 2S(ρ)), so no ∞ − ∞ arises
--   - encoding: T degradable: ∃ channel T′ with T′ ∘ T = T_c, T_c the conjugate channel of the (Gaussian) dilation → ∃ a complement T_c of T from some isometry (published Frontier18.P01.Complementary) and a channel T′ with T′ ∘ T = T_c on all states; reason: complements of a channel are related by partial isometries of their environments (Stinespring uniqueness), so degradability does not depend on the dilation
--   - encoding: p. 4 convention T: γ ↦ XγXᵀ + Y with X = D, Y = CγECᵀ, γE = 𝟙, S = (A B; C D) symplectic → T is IsGaussianChannel Dᵀ (C Cᵀ) T in the convention of Eq. (2) (χ_{T(ρ)}(ξ) = χ_ρ(Dᵀξ)e^{−ξ·CCᵀξ/4}), S = fromBlocks A B C D with SσSᵀ = σ_E ⊕ σ_S; reason: X_{p.4} = X_{Eq.(2)}ᵀ; the vacuum environment gives Y = CCᵀ; the channel of the dilation is the unique map with this action
--   - reading: Q(T) = max{0, log₂|det X| − log₂|1 − det X|} at det X ∈ {0, 1} → extended-real value with log₂ 0 = −∞: +∞ at det X = 1, 0 at det X = 0; reason: the printed formula is undefined in ℝ at these points; the extended-real reading gives the identity channel's infinite capacity and the replacement channel's zero (planning boundary reading)
-- source:
--   M. M. Wolf, D. Pérez-García, G. Giedke, Quantum Capacities of Bosonic Channels, arXiv:quant-ph/0606132v1, p. 4 ("Since for N_E = N_S = 1 ... given by Eq.(12) with η = det X")

import Mathlib
import Definitions.hex_cb.hex_b4.Def_QAlgorithms_Papers_Independent_Dependency50_P33
import Definitions.hex_17.hex_43.Def_QAlgorithms_Papers_Independent_Frontier18_P01
import Definitions.hex_43.hex_5e.Def_WolfBosonicCap_PhaseSpace
import Definitions.hex_e0.hex_d7.Def_WolfBosonicCap_Moments
import Definitions.hex_d3.hex_a1.Def_WolfBosonicCap_Composite
import Definitions.hex_73.hex_19.Def_WolfBosonicCap_GaussianChannel
import Definitions.hex_75.hex_71.Def_WolfBosonicCap_Capacity
import Definitions.hex_7a.hex_4f.Def_WolfBosonicCap_Degradable
import Definitions.hex_bc.hex_93.Def_WolfBosonicCap_OneWayDistillation
import Definitions.hex_fc.hex_57.Def_WolfBosonicCap_Teleportation

open Matrix
open scoped ComplexOrder
open QAlgorithms.Papers.Independent.Dependency50.P33 (IsDensity IsTraceClass IsTraceClassChannel)

attribute [local instance] Classical.propDecidable

namespace WolfBosonicCap

/-- (arXiv:quant-ph/0606132v1, p. 4): single-mode channels with a one-mode vacuum environment
(`N_S = N_E = 1`). (a) For every `2 × 2` matrix, `XσXᵀσᵀ = (det X) 𝟙`; (b) with non-singular blocks,
`T` or `T_c` is degradable; (c) every such channel has `Q(T) = max{0, log₂|det X| − log₂|1 − det X|}`
(Eq. (12) with `η = det X`). -/
theorem single_mode_capacity :
    (∀ X : Matrix (Phase (Fin 1)) (Phase (Fin 1)) ℝ,
      X * symplecticForm (Fin 1) * Xᵀ * (symplecticForm (Fin 1))ᵀ = X.det • 1) ∧
    (∀ (A B C D : Matrix (Phase (Fin 1)) (Phase (Fin 1)) ℝ), IsSymplecticDilation A B C D →
      IsUnit A.det → IsUnit B.det → IsUnit C.det → IsUnit D.det →
      ∀ T : Op (Fin 1) → Op (Fin 1), IsGaussianChannel Dᵀ (C * Cᵀ) T →
        IsDegradable T ∨ IsAntiDegradable T) ∧
    (∀ (A B C D : Matrix (Phase (Fin 1)) (Phase (Fin 1)) ℝ), IsSymplecticDilation A B C D →
      ∀ T : Op (Fin 1) → Op (Fin 1), IsGaussianChannel Dᵀ (C * Cᵀ) T →
        qCap T = capFormula D.det) := by sorry

end WolfBosonicCap
