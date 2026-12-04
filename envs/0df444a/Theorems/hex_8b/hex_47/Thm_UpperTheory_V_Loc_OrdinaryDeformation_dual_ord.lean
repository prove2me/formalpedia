-- Prove2me | Theorems.hex_8b.hex_47.Thm_UpperTheory_V_Loc_OrdinaryDeformation_dual_ord
-- name    : UpperTheory.V.Loc.OrdinaryDeformation.dual_ord
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T07:36:08.649515+00:00
-- url     : https://prove2.me/theorems/8b47e872-5b8c-5e82-bcc7-42788f12720e
-- title:
--   Ordinary Deformation: dual ord
-- statement:
--   The Ordinary Deformation construction uses the dual ord property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/PadicHodgeTheory/OrdDual.lean#L140-L204
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/PadicHodgeTheory/OrdDual.lean#L140-L204

import Definitions.hex_ae.hex_42.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PadicHodgeTheory_OrdinaryDeformation
import Definitions.hex_34.hex_d0.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PadicHodgeTheory_DualCr
import Definitions.hex_38.hex_4d.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PadicHodgeTheory_DimZ1fCrystallineDeformation
import Definitions.hex_11.hex_58.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_UnitaryThreeGroups_DefCoc
import Definitions.hex_81.hex_9b.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_UnitaryThreeGroups_DefCob
import Definitions.hex_80.hex_ab.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_UnitaryThreeGroups_AdRepBaseLiftApply
import Definitions.hex_13.hex_a4.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PadicHodgeTheory_OrdDual
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.Loc ReciprocityTheory.Gal Module UpperTheory.V.Loc UpperTheory.V.U3 UpperTheory.V.Alg IsLocalRing Topology TrivSqZeroExt
open UpperTheory UpperTheory.V UpperTheory.V.Loc UpperTheory.V.Loc.OrdinaryDeformation

theorem UpperTheory.V.Loc.OrdinaryDeformation.dual_ord (hP : LocalPublishedTheorems) {l : ℕ} [Fact l.Prime] {O : Type} [CommRing O] [IsDomain O]
    [IsDiscreteValuationRing O] [CharZero O] [Algebra ℤ_[l] O] [Module.Finite ℤ_[l] O]
    [IsAdicComplete (maximalIdeal O) O] (D : Dat3 l O) (E : Type) [Field E] [Algebra ℚ_[l] E]
    [Module.Finite ℚ_[l] E] [Algebra O E] [Algebra ℤ_[l] E] [IsScalarTower ℤ_[l] O E] [IsScalarTower ℤ_[l] ℚ_[l] E]
    (r' : GQ l →* GG 3 (DualNumber E)) (hr : D.InDcr (fstHom E E E : DualNumber E →+* E) r') :
    D.InDord (fstHom E E E : DualNumber E →+* E) r' := by sorry
