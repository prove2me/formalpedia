-- Prove2me | Theorems.hex_aa.hex_ac.Thm_Formalism_MainNotions_DIV_chainG
-- name    : Formalism.MainNotions.DIV.chainG
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T06:50:20.508074+00:00
-- url     : https://prove2.me/theorems/aaace0e8-e83c-5ec2-8c33-93992452caee
-- title:
--   DIV: chain G
-- statement:
--   The DIV construction uses the chain G property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/Divisibility/AdmissibleRank/PropositionATypePrimesAdmissible.lean#L341-L364
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/Divisibility/AdmissibleRank/PropositionATypePrimesAdmissible.lean#L341-L364

import Mathlib
import Definitions.hex_39.hex_7e.Def_Formalism_SharpRestriction_Divisibility_LiftErrorLocal
import Definitions.hex_51.hex_44.Def_Formalism_SharpRestriction_Divisibility_ThetaNormsAndLinks
import Definitions.hex_26.hex_53.Def_Formalism_SharpRestriction_Divisibility_FamilyThetaDenominatorValues
import Definitions.hex_09.hex_6e.Def_Formalism_SharpRestriction_Divisibility_BoundaryLocalData
import Definitions.hex_9a.hex_67.Def_Formalism_SharpRestriction_Divisibility_AdmissibleRank_NoBoundaryComponentOfAbelianAtGenericPoints
import Definitions.hex_69.hex_c7.Def_Formalism_SharpRestriction_Divisibility_ChainOperators_CutDivD
import Definitions.hex_dc.hex_85.Def_Formalism_SharpRestriction_Divisibility_ChainOperators_CutKapD
import Definitions.hex_c5.hex_fc.Def_Formalism_SharpRestriction_Divisibility_ChainOperators_RankInputBounds
import Definitions.hex_54.hex_ea.Def_Formalism_SharpRestriction_Divisibility_ChainOperators_GeometricGenericity
import Definitions.hex_38.hex_2f.Def_Formalism_SharpRestriction_Divisibility_IsotypicCorollary
import Definitions.hex_d1.hex_c2.Def_Formalism_SharpRestriction_Divisibility_AdmissibleRank_PropositionATypePrimesAdmissible
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.DIV
open Formalism.BasicNotions Formalism.MainNotions

theorem Formalism.MainNotions.DIV.chainG (𝒞 : FamClass) (Ob : WeightFamilies.ObjClass) (O8 : WeightAlgebra.ObjClass) (O18 : LiftErrorLocal.ObjClass) (ka : ℝ)
    (h08b : WeightFamilies.ClosedAbsoluteShare Ob 𝒞) (h08 : WeightAlgebra.ClosedSupNormFirstForm O8 𝒞) (h66 : BoundaryLocalData.ClosedFamilyKeyFormula 𝒞 ka)
    (hIn : ThetaNormsAndLinks.ClosedAbsoluteShare 𝒞)
    (h18 : LiftErrorLocal.ClosedAbsoluteShare O18 𝒞) :
    ∃ (sb : WeightFamilies.Sel) (s8 : WeightAlgebra.Sel) (C1 C2 C3 CA CD : ℝ), Closed 𝒞 fun Fm _ =>
      ∀ (K0 : WeightAlgebra.KAdm) (H : WeightAlgebra.KHyp) (CRd : ℝ), 2 ≤ K0.CRm → 2 ≤ CRd →
      ∀ (XF : ∀ x (hx : Fm.x1 < x) (i : Fm.Ix x), LiftErrorLocal.Loc (Fm.D x i) (Fm.ex x hx i).nch)
        (ZF : ∀ x (hx : Fm.x1 < x) (i : Fm.Ix x), ThetaNormsAndLinks.Loc8 (XF x hx i))
        (YF : BoundaryLocalData.ProvF Fm (fun x hx i => (XF x hx i).P6)),
        LvG Fm XF ZF YF Ob O8 O18 (gK sb K0) H (rankConstantOfSelection sb s8 K0 H) (rankExponentOfSelection sb s8 K0 H) (gCR sb s8 K0 H) CRd →
        WeightAlgebra.ConclusionF1 Fm (fun x hx i => (XF x hx i).B) (fun x hx i => (XF x hx i).P6)
                      (fun x hx i => (XF x hx i).W) H (rankConstantOfSelection sb s8 K0 H) (rankExponentOfSelection sb s8 K0 H) (gCR sb s8 K0 H) ∧
          ThetaNormsAndLinks.ConclusionOnFamily Fm XF H (rankConstantOfSelection sb s8 K0 H) (rankExponentOfSelection sb s8 K0 H) (gCR sb s8 K0 H) CRd ∧
          LiftErrorLocal.OrbitValuationBound Fm XF CRd C1 C2 C3 CA CD := by sorry
