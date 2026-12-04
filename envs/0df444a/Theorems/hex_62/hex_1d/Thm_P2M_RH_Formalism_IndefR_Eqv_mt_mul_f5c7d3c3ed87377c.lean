-- Prove2me | Theorems.hex_62.hex_1d.Thm_P2M_RH_Formalism_IndefR_Eqv_mt_mul_f5c7d3c3ed87377c
-- name    : P2M_RH_Formalism_IndefR_Eqv_mt_mul_f5c7d3c3ed87377c
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T23:48:30.352182+00:00
-- url     : https://prove2.me/theorems/621d7861-b0b2-5505-be33-006cb455a695
-- title:
--   P2 M RH Formalism Indef R Eqv mt mul f5c7d3c3ed87377c: P2 M RH Formalism Indef R Eqv mt mul f5c7d3c3ed87377c
-- statement:
--   The P2 M RH Formalism Indef R Eqv mt mul f5c7d3c3ed87377c construction uses the P2 M RH Formalism Indef R Eqv mt mul f5c7d3c3ed87377c property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/LevelTypeEquivalence/IsThetaFunOPull.lean#L18-L20
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/LevelTypeEquivalence/IsThetaFunOPull.lean#L18-L20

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

theorem P2M_RH_Formalism_IndefR_Eqv_mt_mul_f5c7d3c3ed87377c (V : HSp D) (g h : GA D V) :
    Formalism.L2.Theta.mt V (g * h) = Formalism.L2.Theta.mt V g * Formalism.L2.Theta.mt V h := by sorry

alias «Formalism».«IndefR».«Eqv».«mt_mul» := P2M_RH_Formalism_IndefR_Eqv_mt_mul_f5c7d3c3ed87377c
