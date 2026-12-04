-- Prove2me | Theorems.hex_5c.hex_0e.Thm_P2M_Formalism_IndefR_Mi_perp_of_embP__5d971d7ebb6f
-- name    : P2M_Formalism_IndefR_Mi_perp_of_embP__5d971d7ebb6f
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T11:49:37.052165+00:00
-- url     : https://prove2.me/theorems/5c0e7c74-a244-5e11-9eed-042ffdb93c4a
-- title:
--   P2 M Formalism Indef R Mi perp of emb P  5d971d7ebb6f: P2 M Formalism Indef R Mi perp of emb P  5d971d7ebb6f
-- statement:
--   The P2 M Formalism Indef R Mi perp of emb P  5d971d7ebb6f construction uses the P2 M Formalism Indef R Mi perp of emb P  5d971d7ebb6f property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/RealSeparation/FrameMatEqGlobal.lean#L35-L46
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/RealSeparation/FrameMatEqGlobal.lean#L35-L46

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

theorem P2M_Formalism_IndefR_Mi_perp_of_embP__5d971d7ebb6f (hι : HSpace.IsIsomEmb A T ι) :
    Formalism.UG.cT (D.sp.cm.sig : D.host.E →+* D.host.E) (frameMat T A ι) * T.gram * (1 - frameMat T A ι * embP' A T ι) = 0 := by sorry

alias «Formalism».«IndefR».«Mi».«perp_of_embP'» := P2M_Formalism_IndefR_Mi_perp_of_embP__5d971d7ebb6f
