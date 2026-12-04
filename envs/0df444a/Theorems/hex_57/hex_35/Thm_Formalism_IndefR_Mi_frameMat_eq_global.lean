-- Prove2me | Theorems.hex_57.hex_35.Thm_Formalism_IndefR_Mi_frameMat_eq_global
-- name    : Formalism.IndefR.Mi.frameMat_eq_global
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T10:12:20.668142+00:00
-- url     : https://prove2.me/theorems/5735d3b9-18d0-54c9-ab38-a74363351381
-- title:
--   Mi: frame Mat eq global
-- statement:
--   The Mi construction uses the frame Mat eq global property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/RealSeparation/FrameMatEqGlobal.lean#L19-L21
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/RealSeparation/FrameMatEqGlobal.lean#L19-L21

import Definitions.hex_e1.hex_50.Def_Formalism_LocalToGlobal_IndefiniteReal_RealSeparation_ExistsLeftInvOfIndep
import Definitions.hex_a5.hex_f3.Def_Formalism_LocalToGlobal_GlobalTheory_VolumeCarry_VolumeTheoremTwoOfRationalFrames
import Definitions.hex_67.hex_a6.Def_Formalism_LocalToGlobal_IndefiniteReal_LevelTypeEquivalence_GEqBase
import Definitions.hex_04.hex_20.Def_Formalism_LocalToGlobal_IndefiniteReal_LevelTypeEquivalence_GrowthMod
import Definitions.hex_69.hex_f2.Def_Formalism_LocalToGlobal_IndefiniteReal_RealSeparation_FrameMatEqGlobal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum Formalism.IndefR.Eqv MeasureTheory
  IsDedekindDomain NumberField
open Formalism Formalism.IndefR Formalism.IndefR.Mi
set_option synthInstance.maxHeartbeats 400000
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {A T : HSp D} {ι : A.V →ₗ[D.host.E] T.V}

theorem Formalism.IndefR.Mi.frameMat_eq_global : frameMat T A ι = Formalism.L2.GlobalTheoryTheory.VolumeCarry.frameMat D T A ι := by sorry
