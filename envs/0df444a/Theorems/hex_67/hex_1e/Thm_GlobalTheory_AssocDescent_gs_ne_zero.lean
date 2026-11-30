-- Prove2me | Theorems.hex_67.hex_1e.Thm_GlobalTheory_AssocDescent_gs_ne_zero
-- name    : GlobalTheory.AssocDescent.gs_ne_zero
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T08:07:25.270611+00:00
-- url     : https://prove2.me/theorems/671ea290-adf4-40cf-bb72-ba8909590064
-- title:
--   Assoc Descent: gs ne zero
-- statement:
--   The Assoc Descent construction uses the gs ne zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaFamilyOrigin/LbIsoOfAssociatedGermsFlat.lean#L30-L38
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaFamilyOrigin/LbIsoOfAssociatedGermsFlat.lean#L30-L38

import Mathlib
import Definitions.hex_39.hex_8c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ThetaCore
import Definitions.hex_2f.hex_29.Def_Development_AbelianVarietyTheory_Proofs_ThetaFamilyOrigin_LbIsoOfAssociatedGermsFlat
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.AssocDescent
variable {X Y : Scheme.{0}}

theorem GlobalTheory.AssocDescent.gs_ne_zero [IsIntegral X] {L : LB X} (s : L.Sec) (hs : ∃ i, s.f i ≠ 0) (x : X) (j : L.ι) (hj : x ∈ L.U j) :
    gs (𝟙 X) x _ (s.f j) ≠ 0 := by sorry
