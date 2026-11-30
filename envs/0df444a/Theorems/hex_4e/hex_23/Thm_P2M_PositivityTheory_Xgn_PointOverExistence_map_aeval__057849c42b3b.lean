-- Prove2me | Theorems.hex_4e.hex_23.Thm_P2M_PositivityTheory_Xgn_PointOverExistence_map_aeval__057849c42b3b
-- name    : P2M_PositivityTheory_Xgn_PointOverExistence_map_aeval__057849c42b3b
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T09:21:48.880023+00:00
-- url     : https://prove2.me/theorems/4e235c23-09b5-4845-88ff-369e088b6fc6
-- title:
--   P2 M Positivity Theory Xgn Point Over Existence map aeval  057849c42b3b: P2 M Positivity Theory Xgn Point Over Existence map aeval  057849c42b3b
-- statement:
--   The P2 M Positivity Theory Xgn Point Over Existence map aeval  057849c42b3b construction uses the P2 M Positivity Theory Xgn Point Over Existence map aeval  057849c42b3b property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/TorusUniformisation/ChowMahlerFamilies/ExistsPointOverNonvanishing.lean#L32-L37
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/TorusUniformisation/ChowMahlerFamilies/ExistsPointOverNonvanishing.lean#L32-L37

import Mathlib
import Mathlib
import Definitions.hex_bf.hex_6c.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_ExistsPowSubMemSpanOfIsUnitModOfIsAlgClosed
import Definitions.hex_6d.hex_8a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArithmeticIntersection_RationalSections_ThmISt
import Definitions.hex_11.hex_e4.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_ExistsPointOverNonvanishing
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial NumberField ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI.I2 GlobalTheory.CompanionTheory.Ar.Flat
open PositivityTheory PositivityTheory.Xgn PositivityTheory.Xgn.PointOverExistence
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]

theorem P2M_PositivityTheory_Xgn_PointOverExistence_map_aeval__057849c42b3b {S T : Type} [CommRing S] [CommRing T] (j : S →+* T) (u : (Σ k, ι k) → S)
    (g : MRing ι) : j (aeval u g) = aeval (fun p => j (u p)) g := by sorry

alias «PositivityTheory».«Xgn».«PointOverExistence».«map_aeval'» := P2M_PositivityTheory_Xgn_PointOverExistence_map_aeval__057849c42b3b
