-- Prove2me | Theorems.hex_53.hex_c7.Thm_P2M_Formalism_IndefR_Fin_LevelGroupLemmas_mt_resG__239199bf1c57
-- name    : P2M_Formalism_IndefR_Fin_LevelGroupLemmas_mt_resG__239199bf1c57
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T01:34:23.270856+00:00
-- url     : https://prove2.me/theorems/53c7b68f-6c93-52f5-a2b4-679ebe3b18cf
-- title:
--   P2 M Formalism Indef R Fin Level Group Lemmas mt res G  239199bf1c57: P2 M Formalism Indef R Fin Level Group Lemmas mt res G  239199bf1c57
-- statement:
--   The P2 M Formalism Indef R Fin Level Group Lemmas mt res G  239199bf1c57 construction uses the P2 M Formalism Indef R Fin Level Group Lemmas mt res G  239199bf1c57 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/FinitePlaces/AlgebraMapAEEqZero.lean#L51-L54
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/FinitePlaces/AlgebraMapAEEqZero.lean#L51-L54

import Definitions.hex_23.hex_32.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_SbHalfHalfInd
import Definitions.hex_2b.hex_d9.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_FinPartDetAtInvInt
import Definitions.hex_03.hex_57.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_FstACoordOfInfPart
import Definitions.hex_d4.hex_42.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_IdemSum
import Definitions.hex_82.hex_db.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_VacExA
import Definitions.hex_d8.hex_14.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_AlgebraMapAEEqZero
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta MeasureTheory IsDedekindDomain NumberField Matrix
open Formalism.IndefR.Datum
open scoped TensorProduct
open Formalism Formalism.IndefR Formalism.IndefR.Fin Formalism.IndefR.Fin.LevelGroupLemmas
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}

theorem P2M_Formalism_IndefR_Fin_LevelGroupLemmas_mt_resG__239199bf1c57 {V : HSp D} {ε : AF D.host.F} (hε : IsIdempotentElem ε) (g : GA D V) :
    Formalism.L2.Theta.mt V (resG V ε g) = 1 + algebraMap (AF D.host.F) (AE D) ε • (Formalism.L2.Theta.mt V g - 1) := by sorry

alias «Formalism».«IndefR».«Fin».«LevelGroupLemmas».«mt_resG'» := P2M_Formalism_IndefR_Fin_LevelGroupLemmas_mt_resG__239199bf1c57
