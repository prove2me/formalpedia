-- Prove2me | Theorems.hex_c9.hex_b1.Thm_Formalism_MainNotions_DIV_ONInF_of
-- name    : Formalism.MainNotions.DIV.ONInF_of
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T19:18:44.408129+00:00
-- url     : https://prove2.me/theorems/c9b15243-86e1-5cdc-b409-f8696d7a3afc
-- title:
--   DIV: ONIn F of
-- statement:
--   The DIV construction uses the ONIn F of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/Divisibility/AdmissibleRank/PropositionATypePrimesAdmissible.lean#L455-L477
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/Divisibility/AdmissibleRank/PropositionATypePrimesAdmissible.lean#L455-L477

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
variable {eps : ℝ} (Fm : FamP eps)
variable (OF : PDVN.ONObjF Fm)

theorem Formalism.MainNotions.DIV.ONInF_of (H : WeightAlgebra.KHyp) (C2h A2 CR CRd C6 C1 C2 C3 CA CD : ℝ)
    (p08 : WeightAlgebra.ConclusionF1 Fm (fun x hx i => (OF x hx i).X.B)
      (fun x hx i => (OF x hx i).X.P6)
      (fun x hx i => (OF x hx i).X.W) H C2h A2 CR)
    (p08' : WeightAlgebra.ConclusionF1 Fm (fun x hx i => (OF x hx i).X'.B)
      (fun x hx i => (OF x hx i).X'.P6)
      (fun x hx i => (OF x hx i).X'.W) H C2h A2 CR)
    (pIn : ThetaNormsAndLinks.ConclusionOnFamily Fm (fun x hx i => (OF x hx i).X) H C2h A2 CR CRd)
    (pIn' : ∃ x0 : ℝ, ∀ x (hx : Fm.x1 < x), x0 ≤ x → ∀ i : Fm.Ix x,
      LiftErrorLocal.LemmaBWeightBound (Fm.D x i) (OF x hx i).X' CRd ∧ ThetaNormsAndLinks.WeightGeneratorsInLattice (Fm.D x i) (OF x hx i).X' ∧
        ThetaNormsAndLinks.RunConditions (Fm.D x i) (Fm.L x i) (OF x hx i).X' H C2h A2 CR (Fm.Ct + 1) CRd ∧ ThetaNormsAndLinks.LinkLatticesEveryPlace (Fm.D x i) (OF x hx i).X')
    (p18 : LiftErrorLocal.OrbitValuationBound Fm (fun x hx i => (OF x hx i).X) CRd C1 C2 C3 CA CD)
    (p02 : ∃ x0 : ℝ, ∀ x (hx : Fm.x1 < x), x0 ≤ x → ∀ i : Fm.Ix x,
      CartierLocalBounds.Conclusion5 (Fm.D x i) (Fm.X x i) (OF x hx i).X.P6 (OF x hx i).c6 C6 ∧
        CartierLocalBounds.Conclusion5 (Fm.D x i) (Fm.X x i) (OF x hx i).X'.P6 (OF x hx i).c6' C6) :
    ∃ x0 : ℝ, ∀ x (hx : Fm.x1 < x), x0 ≤ x → ∀ i : Fm.Ix x,
      ONIn (Fm.L x i) (OF x hx i) H C2h A2 CR (Fm.Ct + 1) CRd C6 CA := by sorry
