-- Prove2me | Theorems.hex_b4.hex_9a.Thm_P2M_RH_Formalism_IndefR_Eqv_continuous_actO_0fe9f1218c69b002
-- name    : P2M_RH_Formalism_IndefR_Eqv_continuous_actO_0fe9f1218c69b002
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T11:55:17.958335+00:00
-- url     : https://prove2.me/theorems/b49a4b67-8594-54f7-9d59-a34d55a3e474
-- title:
--   P2 M RH Formalism Indef R Eqv continuous act O 0fe9f1218c69b002: P2 M RH Formalism Indef R Eqv continuous act O 0fe9f1218c69b002
-- statement:
--   The P2 M RH Formalism Indef R Eqv continuous act O 0fe9f1218c69b002 construction uses the P2 M RH Formalism Indef R Eqv continuous act O 0fe9f1218c69b002 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/LevelTypeEquivalence/IsThetaFunOPull.lean#L110-L112
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/LevelTypeEquivalence/IsThetaFunOPull.lean#L110-L112

import Definitions.hex_fa.hex_2e.Def_Formalism_LocalToGlobal_IndefiniteReal_LevelTypeEquivalence_FuncSt
import Definitions.hex_27.hex_04.Def_Formalism_LocalToGlobal_IndefiniteReal_DatumLemmas
import Definitions.hex_c4.hex_ae.Def_Formalism_LocalToGlobal_BesselHermitianTheta_LemmasWeil
import Definitions.hex_5a.hex_12.Def_Formalism_LocalToGlobal_IndefiniteReal_PHeisFC
import Definitions.hex_08.hex_5c.Def_Formalism_LocalToGlobal_IndefiniteReal_LevelTypeEquivalence_IsThetaFunOPull
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory
  IsDedekindDomain NumberField
open scoped TensorProduct ContDiff
open Formalism Formalism.IndefR Formalism.IndefR.Eqv
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}

theorem P2M_RH_Formalism_IndefR_Eqv_continuous_actO_0fe9f1218c69b002 (S T : HSp D) (g : GA D S) (h : GA D T) : Continuous (actO S T g h) := by sorry

alias «Formalism».«IndefR».«Eqv».«continuous_actO» := P2M_RH_Formalism_IndefR_Eqv_continuous_actO_0fe9f1218c69b002
