-- Prove2me | Theorems.hex_c1.hex_df.Thm_P2M_ChowFormHeightComparison__CF_M_comap_map_dd27e24cf9ae
-- name    : P2M_ChowFormHeightComparison__CF_M_comap_map_dd27e24cf9ae
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T10:05:11.316795+00:00
-- url     : https://prove2.me/theorems/c1dfda02-8663-4d54-9c83-3d94ee951ba0
-- title:
--   P2 M Chow Form Height Comparison  CF M comap map dd27e24cf9ae: P2 M Chow Form Height Comparison  CF M comap map dd27e24cf9ae
-- statement:
--   The P2 M Chow Form Height Comparison  CF M comap map dd27e24cf9ae construction uses the P2 M Chow Form Height Comparison  CF M comap map dd27e24cf9ae property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/MinimalPrimeDimensions/IsProjPrimeOfRelComps.lean#L26-L29
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/MinimalPrimeDimensions/IsProjPrimeOfRelComps.lean#L26-L29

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

theorem P2M_ChowFormHeightComparison__CF_M_comap_map_dd27e24cf9ae {W : Ideal (MvPolynomial (Fin m) (𝓞 K))} (hW : W.IsPrime) (h : W.comap CC = ⊥) :
    (W.map φ).comap φ = W := by sorry

alias «ChowFormHeightComparison₂».«CF».«M».«comap_map» := P2M_ChowFormHeightComparison__CF_M_comap_map_dd27e24cf9ae
