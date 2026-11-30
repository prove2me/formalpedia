-- Prove2me | Theorems.hex_a7.hex_39.Thm_P2M_ChowFormHeightComparison__CF_M_localMult_map__4b830c4ef3b0
-- name    : P2M_ChowFormHeightComparison__CF_M_localMult_map__4b830c4ef3b0
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T13:23:22.693832+00:00
-- url     : https://prove2.me/theorems/a739ee07-a752-5fca-9e39-567292c47726
-- title:
--   P2 M Chow Form Height Comparison  CF M local Mult map  4b830c4ef3b0: P2 M Chow Form Height Comparison  CF M local Mult map  4b830c4ef3b0
-- statement:
--   The P2 M Chow Form Height Comparison  CF M local Mult map  4b830c4ef3b0 construction uses the P2 M Chow Form Height Comparison  CF M local Mult map  4b830c4ef3b0 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/MinimalPrimeDimensions/IsProjPrimeOfRelComps.lean#L84-L91
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/MinimalPrimeDimensions/IsProjPrimeOfRelComps.lean#L84-L91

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

theorem P2M_ChowFormHeightComparison__CF_M_localMult_map__4b830c4ef3b0 (J : Ideal (MvPolynomial (Fin m) (𝓞 K))) (W : Ideal (MvPolynomial (Fin m) K)) [hW : W.IsPrime] :
    localMult (J.map φ) W = localMult J (W.comap φ) := by sorry

alias «ChowFormHeightComparison₂».«CF».«M».«localMult_map'» := P2M_ChowFormHeightComparison__CF_M_localMult_map__4b830c4ef3b0
