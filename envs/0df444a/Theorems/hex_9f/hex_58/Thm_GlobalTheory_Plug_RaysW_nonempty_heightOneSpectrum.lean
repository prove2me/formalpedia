-- Prove2me | Theorems.hex_9f.hex_58.Thm_GlobalTheory_Plug_RaysW_nonempty_heightOneSpectrum
-- name    : GlobalTheory.Plug.RaysW.nonempty_heightOneSpectrum
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-10T21:45:56.480848+00:00
-- url     : https://prove2.me/theorems/9f583898-1f18-57c2-b748-26ebaf4adaee
-- title:
--   Rays W: nonempty height One Spectrum
-- statement:
--   The Rays W construction uses the nonempty height One Spectrum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/HeightProofs/SideWeightRaysOfRayRec.lean#L15-L17
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/HeightProofs/SideWeightRaysOfRayRec.lean#L15-L17

import Mathlib
import Definitions.hex_49.hex_06.Def_Development_AbelianVarietyTheory_Definitions_HeightFunctions_OntoAlong
import Definitions.hex_29.hex_8e.Def_Formalism_LocalToGlobal_NumberFieldFamilies_RamifiedPrimesTrivialTuple
import Definitions.hex_41.hex_aa.Def_Formalism_LocalToGlobal_UnitaryNorms_CharUniq
import Definitions.hex_23.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_SideWeightRaysOfRayRec
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Pj Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Links GlobalTheory.FinalJoin2 GlobalTheory.AtMember GlobalTheory.EX
  GlobalTheory.EX.OB GlobalTheory.Mem GlobalTheory.Mem.Top GlobalTheory.Mem.Top.Bl GlobalTheory.Fc GlobalTheory.BigTop GlobalTheory.BigOn GlobalTheory.Plug GlobalTheory.PlugPt
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.Plug GlobalTheory.Plug.RaysW

theorem GlobalTheory.Plug.RaysW.nonempty_heightOneSpectrum (L : Type) [Field L] [NumberField L] : Nonempty (HeightOneSpectrum (𝓞 L)) := by sorry
