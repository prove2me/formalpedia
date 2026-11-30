-- Prove2me | Theorems.hex_ab.hex_6f.Thm_GlobalTheory_SnMass_FrameDual_frameDualTupleIdeals_castAdd
-- name    : GlobalTheory.SnMass.FrameDual.frameDualTupleIdeals_castAdd
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T07:55:28.448134+00:00
-- url     : https://prove2.me/theorems/ab6f0c60-b446-478c-ade5-2de813af8139
-- title:
--   Frame Dual: frame Dual Tuple Ideals cast Add
-- statement:
--   The Frame Dual construction uses the frame Dual Tuple Ideals cast Add property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/FrameDualTupleIdealsCastAdd.lean#L74-L75
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/FrameDualTupleIdealsCastAdd.lean#L74-L75

import Mathlib
import Definitions.hex_7b.hex_88.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_NCoords
import Definitions.hex_21.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_FrameDualTupleIdealsCastAdd
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Matrix Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.QuantumDeterminants Formalism.MainNotions.S GlobalTheory.SgAlg GlobalTheory.SgGlob GlobalTheory.SnMass
open scoped TensorProduct ENNReal nonZeroDivisors
open GlobalTheory GlobalTheory.SnMass GlobalTheory.SnMass.FrameDual
variable {E : Type} [Field E] [NumberField E]

theorem GlobalTheory.SnMass.FrameDual.frameDualTupleIdeals_castAdd (r : ℕ) (b : Fin r) : id1 E r (Fin.castAdd r b.castSucc) = dInv E (r - b) := by sorry
