-- Prove2me | Theorems.hex_d2.hex_0c.Thm_GlobalTheory_Mem_R3_Reads_liftGroupForms_eq_extended_rationalForms_companion
-- name    : GlobalTheory.Mem.R3.Reads.liftGroupForms_eq_extended_rationalForms_companion
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-10T13:08:14.767691+00:00
-- url     : https://prove2.me/theorems/d20c159c-5688-5408-a171-1828c3aa1e16
-- title:
--   Reads: lift Group Forms eq extended rational Forms companion
-- statement:
--   The Reads construction uses the lift Group Forms eq extended rational Forms companion property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/LiftGroupFormsEqExtendedRationalFormsCompanion.lean#L20-L36
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/LiftGroupFormsEqExtendedRationalFormsCompanion.lean#L20-L36

import Mathlib
import Definitions.hex_97.hex_11.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_DivisionPairOfAdelicFormsFaceColumnsData
import Definitions.hex_d1.hex_53.Def_Formalism_LocalToGlobal_IndefiniteReal_NonzeroIndexPlaceIndepConstants
import Definitions.hex_7d.hex_c8.Def_Formalism_LocalToGlobal_Divisibility_TupUsed
import Definitions.hex_41.hex_76.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LiftGroupFormsEqExtendedRationalFormsCompanion
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_74.hex_6c.Thm_Formalism_FourierDecayAlt_P_MAx2_R2_hT
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.MainNotions NumberField IsDedekindDomain
open Formalism.L2 Formalism.L2.DIV Formalism.L2.Indef Formalism.L2.Rows Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Cx Formalism.IndefR.Lev
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.Mem GlobalTheory.Mem.R3
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.R3 GlobalTheory.Mem.R3.Reads
variable {D : D7} {L : SizeData₂ D} {hT : GatTies D} {Gi : Formalism.MainNotions.G.Inst D L} {Gl : Formalism.MainNotions.G.LatInst D} {K : Formalism.MainNotions.G.Consts} {Yd : DivX D}
  {cX : ExtraC} {ex : Extra D L hT Gi Gl K Yd cX}
set_option maxHeartbeats 2000000

theorem GlobalTheory.Mem.R3.Reads.liftGroupForms_eq_extended_rationalForms_companion (x : TwIn ex) : Formalism.IndefR.RecTie.MtRead x.R.toRealDat x.F.lv2 x.Y.tupT x.Y.hm x.Y.hTop x.Y.hinj x.Y.IL
    (twPOf (divisionPairOfAdelicFormsFaceColumnsData x) x.Y.tupT x.Y.tupTie) := by sorry
