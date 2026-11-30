-- Prove2me | Theorems.hex_49.hex_02.Thm_GlobalTheory_DeRham_MultGrp_coordVal_mul
-- name    : GlobalTheory.DeRham.MultGrp.coordVal_mul
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T00:43:19.122673+00:00
-- url     : https://prove2.me/theorems/4902191b-1fb7-50d3-bfa4-b37d1f3c6e30
-- title:
--   Mult Grp: coord Val mul
-- statement:
--   The Mult Grp construction uses the coord Val mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsFormPrimNeZero.lean#L70-L75
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsFormPrimNeZero.lean#L70-L75

import Mathlib
import Definitions.hex_1e.hex_43.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsKSValueOneOfRetraction
import Definitions.hex_5c.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_LeftEqIffLieVecSmul
import Definitions.hex_37.hex_15.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DpExpEqSumRangeOfVanish
import Definitions.hex_e8.hex_52.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DividedPowerFiltration
import Definitions.hex_23.hex_05.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFormPrimNeZero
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
open CategoryTheory AlgebraicGeometry DividedPowers ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi
  GlobalTheory.CatCoh GlobalTheory.Cris GlobalTheory.DeRham GlobalTheory.Diag MonObj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.DeRham GlobalTheory.DeRham.MultGrp
variable {S : Scheme.{0}} {A A' : Type} [CommRing A] [CommRing A']

theorem GlobalTheory.DeRham.MultGrp.coordVal_mul {Y : Over S} (t : Sp A ⟶ Y.left) (f g : Y ⟶ Gm S) :
    coordVal (t ≫ (f * g).left) = coordVal (t ≫ f.left) * coordVal (t ≫ g.left) := by sorry
