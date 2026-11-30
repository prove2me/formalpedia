-- Prove2me | Theorems.hex_5e.hex_5f.Thm_GlobalTheory_T_lbIso_of_associated_germs_flat
-- name    : GlobalTheory.T.lbIso_of_associated_germs_flat
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T02:45:05.426577+00:00
-- url     : https://prove2.me/theorems/5e5fc222-f6b7-584f-a944-925bf48fefdf
-- title:
--   T: lb Iso of associated germs flat
-- statement:
--   The T construction uses the lb Iso of associated germs flat property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaFamilyOrigin/LbIsoOfAssociatedGermsFlatStatement.lean#L11-L12
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaFamilyOrigin/LbIsoOfAssociatedGermsFlatStatement.lean#L11-L12

import Mathlib
import Definitions.hex_2f.hex_29.Def_Development_AbelianVarietyTheory_Proofs_ThetaFamilyOrigin_LbIsoOfAssociatedGermsFlat
import Definitions.hex_23.hex_ce.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_PullChartIsLB
import Definitions.hex_23.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_ThetaFamilyOrigin_IsVVGenOfIsThetaFamily
import Definitions.hex_4d.hex_79.Def_Development_AbelianVarietyTheory_Proofs_ToricGeometry_ExistsIndepSections
import Definitions.hex_bd.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_ThetaFamilyOrigin_LbIsoOfAssociatedGermsFlatStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory GlobalTheory.ZH
attribute [local instance] Over.cartesianMonoidalCategory
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.lbIso_of_associated_germs_flat : ∀ (X Y : Scheme.{0}) [IsIntegral X] (f : Y ⟶ X) [Flat f] [Surjective f] (L L' : LB X) (s : L.Sec) (s' : L'.Sec), L.IsLB → L'.IsLB → (∃ i, s.f i ≠ 0) → (∀ y : Y, ∃ i i', f y ∈ L.U i ∧ f y ∈ L'.U i' ∧ Associated (gs f y (L.U i) (s.f i)) (gs f y (L'.U i') (s'.f i'))) → LBIso L L' := by sorry
