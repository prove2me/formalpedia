-- Prove2me | Theorems.hex_78.hex_c3.Thm_P2M_Formalism_IndefR_Tow_SobPf_KFin_evalMatrix_bind__mulLeft_7f02e4d7fe51
-- name    : P2M_Formalism_IndefR_Tow_SobPf_KFin_evalMatrix_bind__mulLeft_7f02e4d7fe51
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T03:56:08.842134+00:00
-- url     : https://prove2.me/theorems/78c399ce-faed-55bd-91ba-fbd5f1b57a07
-- title:
--   P2 M Formalism Indef R Tow Sob Pf KFin eval Matrix bind  mul Left 7f02e4d7fe51: P2 M Formalism Indef R Tow Sob Pf KFin eval Matrix bind  mul Left 7f02e4d7fe51
-- statement:
--   The P2 M Formalism Indef R Tow Sob Pf KFin eval Matrix bind  mul Left 7f02e4d7fe51 construction uses the P2 M Formalism Indef R Tow Sob Pf KFin eval Matrix bind  mul Left 7f02e4d7fe51 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/SobolevIteration/TotalDegreeBindLe.lean#L57-L72
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/SobolevIteration/TotalDegreeBindLe.lean#L57-L72

import Definitions.hex_a5.hex_9f.Def_Formalism_LocalToGlobal_IndefiniteReal_SobolevIteration_ArvOSobPfHaar
import Definitions.hex_c5.hex_65.Def_Formalism_LocalToGlobal_IndefiniteReal_SobolevIteration_TotalDegreeBindLe
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum Formalism.IndefR.Mult
  MeasureTheory Matrix Filter Topology
open Formalism Formalism.IndefR Formalism.IndefR.Tow Formalism.IndefR.Tow.SobPf
open Formalism.IndefR.Tow.SobPf.KFin
variable {n : ℕ}

theorem P2M_Formalism_IndefR_Tow_SobPf_KFin_evalMatrix_bind__mulLeft_7f02e4d7fe51 (A : Matrix (Fin n) (Fin n) ℂ) (q : MvPolynomial (Var n) ℂ) (k : Fin n → Fin n → ℂ) :
    evP (MvPolynomial.bind₁ (subst A) q) k = evP q (Matrix.of.symm (A * Matrix.of k)) := by sorry

alias «Formalism».«IndefR».«Tow».«SobPf».«KFin».«evalMatrix_bind₁_mulLeft» := P2M_Formalism_IndefR_Tow_SobPf_KFin_evalMatrix_bind__mulLeft_7f02e4d7fe51
