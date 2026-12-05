-- Prove2me | Theorems.hex_59.hex_8c.Thm_P2M_ChowFormHeightComparison__CF_sum_normSq_unitary_2936bd6c9ad6
-- name    : P2M_ChowFormHeightComparison__CF_sum_normSq_unitary_2936bd6c9ad6
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T23:14:32.937672+00:00
-- url     : https://prove2.me/theorems/598c943b-bd57-596b-b774-89fa7629617c
-- title:
--   P2 M Chow Form Height Comparison  CF sum norm Sq unitary 2936bd6c9ad6: P2 M Chow Form Height Comparison  CF sum norm Sq unitary 2936bd6c9ad6
-- statement:
--   The P2 M Chow Form Height Comparison  CF sum norm Sq unitary 2936bd6c9ad6 construction uses the P2 M Chow Form Height Comparison  CF sum norm Sq unitary 2936bd6c9ad6 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/MinimalPrimeDimensions/SumNormSqUnitary.lean#L20-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/MinimalPrimeDimensions/SumNormSqUnitary.lean#L20-L24

import Mathlib
import Definitions.hex_fb.hex_4f.Def_Development_WeilBound_CoreStatements_MinimalPrimeDimensions_GenIdeal
import Definitions.hex_fe.hex_9d.Def_Development_WeilBound_CoreStatements_HomogeneousNonvanishing_VuSelfKnownTheorem
import Definitions.hex_9c.hex_a9.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__EqOfIsometricTrivShift_3fe2b75811f752db
import Definitions.hex_fa.hex_b6.Def_Development_WeilBound_CoreStatements_MinimalPrimeDimensions_SumNormSqUnitary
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

theorem P2M_ChowFormHeightComparison__CF_sum_normSq_unitary_2936bd6c9ad6 {m : ℕ} {V : Matrix (Fin m) (Fin m) ℂ} (h : star V * V = 1) (x : Fin m → ℂ) :
    ∑ i, ‖(V *ᵥ x) i‖ ^ 2 = ∑ i, ‖x i‖ ^ 2 := by sorry

alias «ChowFormHeightComparison₂».«CF».«sum_normSq_unitary» := P2M_ChowFormHeightComparison__CF_sum_normSq_unitary_2936bd6c9ad6
