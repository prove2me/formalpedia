-- Prove2me | Theorems.hex_cb.hex_18.Thm_P2M_GlobalTheory_AV_AbVar_AdjCalc_comp_zpow__355459e69945
-- name    : P2M_GlobalTheory_AV_AbVar_AdjCalc_comp_zpow__355459e69945
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T15:35:10.639253+00:00
-- url     : https://prove2.me/theorems/cb189cbc-fa80-53b4-af9e-096390d594f4
-- title:
--   P2 M Global Theory AV Ab Var Adj Calc comp zpow  355459e69945: P2 M Global Theory AV Ab Var Adj Calc comp zpow  355459e69945
-- statement:
--   The P2 M Global Theory AV Ab Var Adj Calc comp zpow  355459e69945 construction uses the P2 M Global Theory AV Ab Var Adj Calc comp zpow  355459e69945 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AdjointUniqueAdditiveScalar.lean#L19-L21
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AdjointUniqueAdditiveScalar.lean#L19-L21

import Mathlib
import Definitions.hex_10.hex_56.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsDimEqOne
import Definitions.hex_cb.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AbelianVarietyMumfordClassMulLeftStatement
import Definitions.hex_fb.hex_29.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AbelianVarietyMumfordClassBilinearStatement
import Definitions.hex_d8.hex_99.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AbelianVarietyMumfordClassSymmNaturalAdditiveStatement
import Definitions.hex_7a.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteMumfordClassEqZeroAmpleStatement
import Definitions.hex_50.hex_37.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GeometricPointsDivisible
import Definitions.hex_ff.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AbelianVarietyHomExtPoints
import Definitions.hex_90.hex_06.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdjointUniqueAdditiveScalar
import Theorems.hex_03.hex_1a.Thm_Formalism_BaseCaseIdentities_OrdGE_X

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.Obj CategoryTheory.MonObj TensorProduct
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.HTLat GlobalTheory.Published.AbVarRed GlobalTheory.CechPic GlobalTheory.AV GlobalTheory.AV.AbVar
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.AV GlobalTheory.AV.AbVar GlobalTheory.AV.AbVar.AdjCalc
variable {K : Type} [Field K]

theorem P2M_GlobalTheory_AV_AbVar_AdjCalc_comp_zpow__355459e69945 {X Y G : Over (Sp K)} [GrpObj G] (f : X ⟶ Y) (g : Y ⟶ G) (m : ℤ) :
    f ≫ g ^ m = (f ≫ g) ^ m := by sorry

alias «GlobalTheory».«AV».«AbVar».«AdjCalc».«comp_zpow'» := P2M_GlobalTheory_AV_AbVar_AdjCalc_comp_zpow__355459e69945
