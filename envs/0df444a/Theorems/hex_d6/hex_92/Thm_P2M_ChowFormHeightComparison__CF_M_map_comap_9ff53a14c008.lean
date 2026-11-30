-- Prove2me | Theorems.hex_d6.hex_92.Thm_P2M_ChowFormHeightComparison__CF_M_map_comap_9ff53a14c008
-- name    : P2M_ChowFormHeightComparison__CF_M_map_comap_9ff53a14c008
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T13:23:36.781205+00:00
-- url     : https://prove2.me/theorems/d692122d-73eb-597e-ac0f-7cf71cd26ee2
-- title:
--   P2 M Chow Form Height Comparison  CF M map comap 9ff53a14c008: P2 M Chow Form Height Comparison  CF M map comap 9ff53a14c008
-- statement:
--   The P2 M Chow Form Height Comparison  CF M map comap 9ff53a14c008 construction uses the P2 M Chow Form Height Comparison  CF M map comap 9ff53a14c008 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/MinimalPrimeDimensions/IsProjPrimeOfRelComps.lean#L36-L37
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/MinimalPrimeDimensions/IsProjPrimeOfRelComps.lean#L36-L37

import Definitions.hex_80.hex_5d.Def_Development_WeilBound_CoreStatements_MinimalPrimeDimensions_MemMinimalPrimesIff
import Definitions.hex_11.hex_ad.Def_GroundTheory_HeightsAndTheta_Heights_ArithmeticBezout_LowerBoundConditional
import Definitions.hex_e5.hex_26.Def_Development_WeilBound_CoreStatements_MinimalPrimeDimensions_IsProjPrimeOfRelComps
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open MvPolynomial NumberField IsDedekindDomain
open GroundTheory.Heights₂.Heights
open ChowFormHeightComparison₂ ChowFormHeightComparison₂.CF ChowFormHeightComparison₂.CF.M
attribute [local instance] MvPolynomial.algebraMvPolynomial
variable {K : Type} [Field K] [NumberField K] {m : ℕ}
local notation "φ" => (MvPolynomial.map (algebraMap (𝓞 K) K) : MvPolynomial (Fin m) (𝓞 K) →+* MvPolynomial (Fin m) K)
local notation "CC" => (C : 𝓞 K →+* MvPolynomial (Fin m) (𝓞 K))

theorem P2M_ChowFormHeightComparison__CF_M_map_comap_9ff53a14c008 (W : Ideal (MvPolynomial (Fin m) K)) : (W.comap φ).map φ = W := by sorry

alias «ChowFormHeightComparison₂».«CF».«M».«map_comap» := P2M_ChowFormHeightComparison__CF_M_map_comap_9ff53a14c008
