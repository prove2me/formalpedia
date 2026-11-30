-- Prove2me | Theorems.hex_6a.hex_35.Thm_GlobalTheory_SnMass_FrameDual_absNorm_dInv
-- name    : GlobalTheory.SnMass.FrameDual.absNorm_dInv
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T14:21:53.175259+00:00
-- url     : https://prove2.me/theorems/6a353dd3-6d04-5bdb-bd98-770e7e5484a3
-- title:
--   Frame Dual: abs Norm d Inv
-- statement:
--   The Frame Dual construction uses the abs Norm d Inv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/FrameDualTupleIdealsCastAdd.lean#L92-L95
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/FrameDualTupleIdealsCastAdd.lean#L92-L95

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
variable {F : Type} [Field F] [NumberField F] [Algebra F E]

theorem GlobalTheory.SnMass.FrameDual.absNorm_dInv (j : ℕ) :
    ((FractionalIdeal.absNorm (dInv E j) : ℚ) : ℝ) = |(discr E : ℝ)|⁻¹ ^ j := by sorry
