-- Prove2me | Theorems.hex_63.hex_90.Thm_WolfBosonicCap_gaussian_capacity_bounds
-- name    : WolfBosonicCap.gaussian_capacity_bounds
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T07:27:50.862533+00:00
-- url     : https://prove2.me/theorems/63907b2e-d395-5ae0-94c2-871453bc50f6
-- title:
--   Upper and lower bounds for general Gaussian channels: bottleneck, single-mode bound, Gaussian lower bound
-- statement:
--   1. **Bottleneck inequality.** For Gaussian channels $T_2$ and $T_1$ (composable), $Q(T_1\circ T_2)\le Q(T_2)$. The paper applies this to $T=T_1\circ T_2$ with $T_2$ minimal noise and $T_1$ classical noise.
--   2. **Single-mode upper bound.** Every single-mode Gaussian channel with matrices $(X,Y)$ satisfies
--   $$Q(T)\le\max\{0,\log_2|\det X|-\log_2|1-\det X|\}.$$
--   3. **Gaussian lower bound.** For all Gaussian channels $T_i$, degradable or not,
--   $$Q\Big(\bigotimes_iT_i\Big)\ge\sum_i\sup_{\rho_G}J(\rho_G,T_i),$$
--   the suprema taken over Gaussian input states.
--
--   Differences from the source:
--   - encoding: N bosonic modes with canonical operators R, density operators and channels on L²(ℝ^N) → Fock-basis arrays on ℓ²(M → ℕ) for a finite mode type M; trace class, density operators and channels (CPTP on trace class, all finite amplifications) from the published Dependency50.P33; W_ξ = e^{iξ·R} as the product of the published Fock displacement matrices (Dependency50.P39); reason: unitarily equivalent model (Hermite functions); no cutoff; the same instances
--   - encoding: Q(T) = lim_n (1/n) sup_ρ J(ρ, T^{⊗n}) (Eq. (7)), possibly +∞ → qCap T = ⨆_{n ≥ 1} (1/n) ⨆_ρ J(ρ, T^{⊗n}) in EReal, T^{⊗n} a chosen channel with T^{⊗n}(⊗ρᵢ) = ⊗T(ρᵢ); reason: a_n = sup_ρ J(ρ, T^{⊗n}) ≥ 0 is superadditive (product inputs), so by Fekete's lemma the limit exists in [0, ∞] and equals sup_n a_n/n; the tensor power is unique on trace class
--   - reading: sup over all input states ρ in Eq. (7) → sup over input density operators with finite second moments (χ_ρ of class C²); reason: the class on which the paper's covariance-matrix arguments operate and the entropies of Gaussian-channel outputs are finite; one domain for every item (planning reading, BRIEF repair of Eq. (11))
--   - encoding: J(ρ, T) = S(T(ρ)) − S((T ⊗ id)(ψ)), ψ a purification (Eq. (8)), log base 2 → cohInfo ρ T = (I(ρ, T) − S(ρ))/ln 2 with the published mutual information I(ρ, T) = D((T⊗id)(ψ) ‖ T(ρ) ⊗ ρ_R) and entropy (Frontier18.P01, nats); reason: equal to the printed difference whenever the entropies are finite (I = S(T(ρ)) + S(ρ) − S((T⊗id)ψ)); finite for every input of finite entropy (I ≤ 2S(ρ)), so no ∞ − ∞ arises
--   - encoding: ⊗ᵢ Tᵢ for a set of channels → tensorCh T, a chosen channel P on the modes Σ i, M i with P(⊗ᵢρᵢ) = ⊗ᵢTᵢ(ρᵢ) for trace-class ρᵢ, for a family indexed by Fin k; reason: product operators span a trace-norm dense set and channels are trace-norm continuous, so P is unique on trace class; it exists for channels; every finite set is such a family
--   - generalization: Q(T) ≤ Q(T₂) for T = T₁ ∘ T₂ with T₂ minimal noise (X₂ = X, Y₂ ≤ Y, N_E = N_S) and T₁ classical noise (X₁ = 𝟙) → Q(T₁ ∘ T₂) ≤ Q(T₂) for all Gaussian channels T₁, T₂; reason: the bottleneck inequality the paper invokes holds for every composition; the minimal-noise decomposition of [7] is an instance
--   - reading: Q(T₂) 'again given by Eq.(12) with η = det X' at det X ∈ {0, 1} → extended-real value with log₂ 0 = −∞; reason: same boundary reading as Eq. (12)
-- source:
--   M. M. Wolf, D. Pérez-García, G. Giedke, Quantum Capacities of Bosonic Channels, arXiv:quant-ph/0606132v1, p. 4 ("Due to the bottleneck-inequality ... A lower bound is always given by the r.h.s. of Eq.(11)")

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

/-- (arXiv:quant-ph/0606132v1, p. 4): (a) bottleneck inequality `Q(T₁ ∘ T₂) ≤ Q(T₂)` for Gaussian
channels (applied to `T = T₁ ∘ T₂`, `T₂` minimal noise, `T₁` classical noise); (b) every single-mode
Gaussian channel has `Q(T) ≤ max{0, log₂|det X| − log₂|1 − det X|}`; (c) for all Gaussian channels
`Q(⊗ᵢ Tᵢ) ≥ ∑ᵢ sup_{ρ_G} J(ρ_G, Tᵢ)`. -/
theorem gaussian_capacity_bounds :
    (∀ {M₁ M₂ M₃ : Type} [Fintype M₁] [Fintype M₂] [Fintype M₃]
      (T₁ : Op M₂ → Op M₃) (T₂ : Op M₁ → Op M₂), IsGaussian T₁ → IsGaussian T₂ →
        qCap (T₁ ∘ T₂) ≤ qCap T₂) ∧
    (∀ (X Y : Matrix (Phase (Fin 1)) (Phase (Fin 1)) ℝ) (T : Op (Fin 1) → Op (Fin 1)),
      IsGaussianChannel X Y T → qCap T ≤ capFormula X.det) ∧
    (∀ {k : ℕ} {M M' : Fin k → Type} [∀ i, Fintype (M i)] [∀ i, Fintype (M' i)]
      (T : ∀ i, Op (M i) → Op (M' i)), (∀ i, IsGaussian (T i)) →
        ∑ i, ⨆ (ρ : Op (M i)) (_ : IsGaussianState ρ), cohInfo ρ (T i) ≤ qCap (tensorCh T)) := by sorry

end WolfBosonicCap
