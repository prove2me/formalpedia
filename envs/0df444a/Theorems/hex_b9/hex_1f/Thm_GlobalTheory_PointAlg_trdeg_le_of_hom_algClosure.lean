-- Prove2me | Theorems.hex_b9.hex_1f.Thm_GlobalTheory_PointAlg_trdeg_le_of_hom_algClosure
-- name    : GlobalTheory.PointAlg.trdeg_le_of_hom_algClosure
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-18T00:29:58.357368+00:00
-- url     : https://prove2.me/theorems/b91ff876-60fb-5419-b37a-14b46cd2d535
-- title:
--   Point Alg: trdeg le of hom alg Closure
-- statement:
--   The Point Alg construction uses the trdeg le of hom alg Closure property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ClosedPointOfValuesInSmallAlgClosed.lean#L8-L18
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ClosedPointOfValuesInSmallAlgClosed.lean#L8-L18

import Mathlib
import Definitions.hex_5a.hex_3f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HasRigidCoords
import Definitions.hex_35.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EqMaximalIdealOfTrdegLe
import Definitions.hex_39.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ClosedPointOfValuesInSmallAlgClosed
import Theorems.hex_03.hex_1a.Thm_Formalism_BaseCaseIdentities_OrdGE_X
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing NumberField
open GlobalTheory GlobalTheory.PointAlg

theorem GlobalTheory.PointAlg.trdeg_le_of_hom_algClosure (X Y Z : Type) [Field X] [Field Y] [Field Z] [Algebra ℚ X] [Algebra ℚ Y]
    (f : X →+* AlgebraicClosure Z) (e : Y →+* Z) (he : Function.Surjective e) :
    Algebra.trdeg ℚ X ≤ Algebra.trdeg ℚ Y := by sorry
