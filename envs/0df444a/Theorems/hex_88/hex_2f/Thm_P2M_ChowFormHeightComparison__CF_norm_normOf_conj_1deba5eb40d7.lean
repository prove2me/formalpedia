-- Prove2me | Theorems.hex_88.hex_2f.Thm_P2M_ChowFormHeightComparison__CF_norm_normOf_conj_1deba5eb40d7
-- name    : P2M_ChowFormHeightComparison__CF_norm_normOf_conj_1deba5eb40d7
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T23:07:11.691131+00:00
-- url     : https://prove2.me/theorems/882fec67-9652-5cc7-9487-8ebc456ef728
-- title:
--   P2 M Chow Form Height Comparison  CF norm norm Of conj 1deba5eb40d7: P2 M Chow Form Height Comparison  CF norm norm Of conj 1deba5eb40d7
-- statement:
--   The P2 M Chow Form Height Comparison  CF norm norm Of conj 1deba5eb40d7 construction uses the P2 M Chow Form Height Comparison  CF norm norm Of conj 1deba5eb40d7 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/MinimalPrimeDimensions/SumNormSqUnitary.lean#L36-L62
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/MinimalPrimeDimensions/SumNormSqUnitary.lean#L36-L62

import Mathlib
import Definitions.hex_fb.hex_4f.Def_Development_WeilBound_CoreStatements_MinimalPrimeDimensions_GenIdeal
import Definitions.hex_fe.hex_9d.Def_Development_WeilBound_CoreStatements_HomogeneousNonvanishing_VuSelfKnownTheorem
import Definitions.hex_9c.hex_a9.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__EqOfIsometricTrivShift_3fe2b75811f752db
import Definitions.hex_fa.hex_b6.Def_Development_WeilBound_CoreStatements_MinimalPrimeDimensions_SumNormSqUnitary
import Theorems.hex_f6.hex_ff.Thm_GlobalTheory_DiffVanish_map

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
open NumberField Matrix ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory GlobalTheory.CxPts
open GroundTheory.Heights₂.Heights (HermNorm ArchData)
open ChowFormHeightComparison₂ ChowFormHeightComparison₂.CF

theorem P2M_ChowFormHeightComparison__CF_norm_normOf_conj_1deba5eb40d7 {m : ℕ} {M M' U : Matrix (Fin m) (Fin m) ℂ} (h : M.det ≠ 0) (h' : M'.det ≠ 0)
    (hU : U ∈ Matrix.unitaryGroup (Fin m) ℂ) (e : M' = M.map (starRingEnd ℂ) * U) (u : Fin m → ℂ) :
    (normOf M' h').norm (star u) = (normOf M h).norm u := by sorry

alias «ChowFormHeightComparison₂».«CF».«norm_normOf_conj» := P2M_ChowFormHeightComparison__CF_norm_normOf_conj_1deba5eb40d7
