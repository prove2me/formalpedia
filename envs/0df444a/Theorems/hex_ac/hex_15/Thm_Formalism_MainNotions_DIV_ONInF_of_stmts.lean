-- Prove2me | Theorems.hex_ac.hex_15.Thm_Formalism_MainNotions_DIV_ONInF_of_stmts
-- name    : Formalism.MainNotions.DIV.ONInF_of_stmts
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T06:50:25.725735+00:00
-- url     : https://prove2.me/theorems/ac151eb8-605d-5951-8ce0-eab922e57b17
-- title:
--   DIV: ONIn F of stmts
-- statement:
--   The DIV construction uses the ONIn F of stmts property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/Divisibility/AdmissibleRank/PropositionATypePrimesAdmissible.lean#L485-L525
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/Divisibility/AdmissibleRank/PropositionATypePrimesAdmissible.lean#L485-L525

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
variable {eps : ℝ} (Fm : FamP eps) (OF : PDVN.ONObjF Fm)

theorem Formalism.MainNotions.DIV.ONInF_of_stmts
    (ZF : ∀ x (hx : Fm.x1 < x) (i : Fm.Ix x), ThetaNormsAndLinks.Loc8 (OF x hx i).X)
    (ZF' : ∀ x (hx : Fm.x1 < x) (i : Fm.Ix x), ThetaNormsAndLinks.Loc8 (OF x hx i).X')
    (YF : BoundaryLocalData.ProvF Fm (fun x hx i => (OF x hx i).X.P6)) (YF' : BoundaryLocalData.ProvF Fm (fun x hx i => (OF x hx i).X'.P6))
    (Ob : WeightFamilies.ObjClass) (O8 : WeightAlgebra.ObjClass) (O18 : LiftErrorLocal.ObjClass) (K : WeightAlgebra.KAdm) (H : WeightAlgebra.KHyp)
    (Ch Ah Cq Aq C2h A2 CR ka ka' CRd C1 C2 C3 CA CD CH C6 : ℝ)
    (s08b : WeightFamilies.PacketAlongFamilyInClass Ob K.CG K.AG K.CL K.AL K.CRm H.CK Ch Ah Cq Aq Fm CH)
    (s08 : WeightAlgebra.PeriodFamilyStatement O8 K H Ch Ah Cq Aq C2h A2 CR Fm CH)
    (s66b : BoundaryLocalData.FamilyKeyFormulaOfAdmissible Fm (fun x hx i => (OF x hx i).X.P6) YF ka)
    (s66b' : BoundaryLocalData.FamilyKeyFormulaOfAdmissible Fm (fun x hx i => (OF x hx i).X'.P6) YF' ka')
    (sIn : ThetaNormsAndLinks.AdmF Fm (fun x hx i => (OF x hx i).X) ZF H C2h A2 CR CRd → ThetaNormsAndLinks.ConclusionOnFamily Fm (fun x hx i => (OF x hx i).X) H C2h A2 CR CRd)
    (sIn' : ThetaNormsAndLinks.AdmF Fm (fun x hx i => (OF x hx i).X') ZF' H C2h A2 CR CRd → ThetaNormsAndLinks.ConclusionOnFamily Fm (fun x hx i => (OF x hx i).X') H C2h A2 CR CRd)
    (s18 : LiftErrorLocal.KudlaFamilyStatement O18 H C2h A2 CR CRd C1 C2 C3 CA CD Fm CH)
    (lv : LvG Fm (fun x hx i => (OF x hx i).X) ZF YF Ob O8 O18 K H C2h A2 CR CRd)
    (lv' : LvG Fm (fun x hx i => (OF x hx i).X') ZF' YF' Ob O8 O18 K H C2h A2 CR CRd)
    (s02 : ∃ x0 : ℝ, ∀ x (hx : Fm.x1 < x), x0 ≤ x → ∀ i : Fm.Ix x,
      CartierLocalBounds.Stmt (Fm.D x i) (Fm.X x i) (OF x hx i).X.P6 (OF x hx i).c6 C6 ∧ CartierLocalBounds.Stmt (Fm.D x i) (Fm.X x i) (OF x hx i).X'.P6 (OF x hx i).c6' C6)
    (a02 : ∃ x0 : ℝ, ∀ x (hx : Fm.x1 < x), x0 ≤ x → ∀ i : Fm.Ix x,
      CartierLocalBounds.admitted (Fm.D x i) (Fm.X x i) (OF x hx i).X.P6 (OF x hx i).c6 ∧ CartierLocalBounds.admitted (Fm.D x i) (Fm.X x i) (OF x hx i).X'.P6 (OF x hx i).c6') :
    ∃ x0 : ℝ, ∀ x (hx : Fm.x1 < x), x0 ≤ x → ∀ i : Fm.Ix x,
      ONIn (Fm.L x i) (OF x hx i) H C2h A2 CR (Fm.Ct + 1) CRd C6 CA := by sorry
