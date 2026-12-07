-- Prove2me | Theorems.hex_91.hex_5a.Thm_GlobalTheory_T_continuous_heckeCharacterFinitePart
-- name    : GlobalTheory.T.continuous_heckeCharacterFinitePart
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T19:24:09.692844+00:00
-- url     : https://prove2.me/theorems/915a92e1-1110-528f-aacd-6cdb898b5a1f
-- title:
--   T: continuous hecke Character Finite Part
-- statement:
--   The T construction uses the continuous hecke Character Finite Part property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ContinuousHeckeCharacterFinitePartStatement.lean#L16-L17
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ContinuousHeckeCharacterFinitePartStatement.lean#L16-L17

import Mathlib
import Definitions.hex_36.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContinuousHeckeCharacterFinitePart
import Mathlib
import Definitions.hex_c6.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContinuousPhaseAt
import Definitions.hex_d1.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContinuousHeckeCharacterFinitePartStatement
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_fe.hex_f3.Thm_Formalism_FourierDecayAlt_P_NFRadRedLocSec_pt

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField MeasureTheory
open scoped Classical
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum
open Formalism.MainNotions.TaylorLogMetric (VC embT tor0 Hf lamOf area Th U)
open Formalism.MainNotions.StandardLatticesGL3 (WeilO HeckeU TT stdL pt oddE0)
open GlobalTheory.NormExact
attribute [local instance] Formalism.BasicNotions.Host.cmStar
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.continuous_heckeCharacterFinitePart : ∀ {D : D7} {N : ℕ} (c : HeckeU D N), Continuous (GlobalTheory.HeckeUChar.finChar c) := by sorry
