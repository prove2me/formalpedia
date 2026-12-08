-- Prove2me | Theorems.hex_77.hex_e0.Thm_WolfBosonicCap_coherent_info_concave_cm
-- name    : WolfBosonicCap.coherent_info_concave_cm
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T07:27:31.090764+00:00
-- url     : https://prove2.me/theorems/77e0a5f6-80f4-5855-9724-c5ea7022491a
-- title:
--   Concavity of the coherent information in the covariance matrix for degradable Gaussian channels
-- statement:
--   Let $T$ be a degradable Gaussian channel and, for a covariance matrix $\gamma$ ($\gamma+i\sigma\ge0$), let $\rho_G(\gamma)$ be the centered Gaussian state with covariance matrix $\gamma$. Then:
--
--   1. $J(\rho_G(\gamma),T)$ is finite for every $\gamma$;
--   2. $\gamma\mapsto J(\rho_G(\gamma),T)$ is concave on the convex set of covariance matrices;
--   3. every local maximum of this function on that set is a global maximum.
--
--   Differences from the source:
--   - encoding: N bosonic modes with canonical operators R, density operators and channels on L²(ℝ^N) → Fock-basis arrays on ℓ²(M → ℕ) for a finite mode type M; trace class, density operators and channels (CPTP on trace class, all finite amplifications) from the published Dependency50.P33; W_ξ = e^{iξ·R} as the product of the published Fock displacement matrices (Dependency50.P39); reason: unitarily equivalent model (Hermite functions); no cutoff; the same instances
--   - encoding: J(ρ, T) = S(T(ρ)) − S((T ⊗ id)(ψ)), ψ a purification (Eq. (8)), log base 2 → cohInfo ρ T = (I(ρ, T) − S(ρ))/ln 2 with the published mutual information I(ρ, T) = D((T⊗id)(ψ) ‖ T(ρ) ⊗ ρ_R) and entropy (Frontier18.P01, nats); reason: equal to the printed difference whenever the entropies are finite (I = S(T(ρ)) + S(ρ) − S((T⊗id)ψ)); finite for every input of finite entropy (I ≤ 2S(ρ)), so no ∞ − ∞ arises
--   - encoding: T degradable: ∃ channel T′ with T′ ∘ T = T_c, T_c the conjugate channel of the (Gaussian) dilation → ∃ a complement T_c of T from some isometry (published Frontier18.P01.Complementary) and a channel T′ with T′ ∘ T = T_c on all states; reason: complements of a channel are related by partial isometries of their environments (Stinespring uniqueness), so degradability does not depend on the dilation
--   - reading: J becomes a concave function of the CM → concavity of γ ↦ J(ρ_G(γ), T) for centered Gaussian inputs, valued in ℝ after the finiteness clause; reason: the J of a non-Gaussian input is not a function of its CM; displacements are local unitaries and do not change J; the quantity is the one maximized in Eq. (11) (planning reading)
-- source:
--   M. M. Wolf, D. Pérez-García, G. Giedke, Quantum Capacities of Bosonic Channels, arXiv:quant-ph/0606132v1, pp. 3–4 ("J becomes a concave function of the CM such that local maxima are global ones")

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

/-- (arXiv:quant-ph/0606132v1, pp. 3–4): for a degradable Gaussian channel `T` the coherent
information of the Gaussian input with covariance matrix `γ` is finite and a concave function of `γ`
on the set of covariance matrices, so every local maximum is a global one. -/
theorem coherent_info_concave_cm {M M' : Type} [Fintype M] [Fintype M'] (T : Op M → Op M')
    (hG : IsGaussian T) (hdeg : IsDegradable T) :
    (∀ γ ∈ validCM M, cohInfo (gaussState 0 γ) T ≠ ⊤ ∧ cohInfo (gaussState 0 γ) T ≠ ⊥) ∧
    ConcaveOn ℝ (validCM M) (fun γ => (cohInfo (gaussState 0 γ) T).toReal) ∧
    ∀ γ₀ ∈ validCM M,
      IsLocalMaxOn (fun γ => (cohInfo (gaussState 0 γ) T).toReal) (validCM M) γ₀ →
        IsMaxOn (fun γ => (cohInfo (gaussState 0 γ) T).toReal) (validCM M) γ₀ := by sorry

end WolfBosonicCap
