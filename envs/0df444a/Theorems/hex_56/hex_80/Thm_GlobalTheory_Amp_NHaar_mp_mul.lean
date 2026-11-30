-- Prove2me | Theorems.hex_56.hex_80.Thm_GlobalTheory_Amp_NHaar_mp_mul
-- name    : GlobalTheory.Amp.NHaar.mp_mul
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T21:16:53.579135+00:00
-- url     : https://prove2.me/theorems/568081f0-1c79-5d28-bcac-2a4726a73133
-- title:
--   NHaar: mp mul
-- statement:
--   The NHaar construction uses the mp mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/FlagUnipotentLebesgueMeasureIsHaarOn.lean#L236-L247
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/FlagUnipotentLebesgueMeasureIsHaarOn.lean#L236-L247

import Mathlib
import Definitions.hex_16.hex_2d.Def_Formalism_FormalDegreeBessel_FinalG
import Definitions.hex_83.hex_1e.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_BlockAnti
import Definitions.hex_6a.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsotropicLeviEmbeddingHomomorphismProperties
import Definitions.hex_68.hex_29.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsotropicStabilizerRadicalStructure
import Definitions.hex_c3.hex_80.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_UnipotentLeviRadicalCoordsHomeomorphStatement
import Definitions.hex_02.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_FlagUnipotentLebesgueMeasureIsHaarOn
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Formalism.QuantumDeterminants Formalism.MainNotions.S GlobalTheory.SgInf GlobalTheory.Amp
open scoped InnerProductSpace ENNReal
noncomputable section
open GlobalTheory GlobalTheory.Amp GlobalTheory.Amp.NHaar

theorem GlobalTheory.Amp.NHaar.mp_mul (k r : ℕ) (q0 : (UT r → ℂ) × PPar k r) :
    ∃ T : (UT r → ℂ) × PPar k r → (UT r → ℂ) × PPar k r, MeasurePreserving T volume volume ∧
      ∀ q, coord k r q0 * coord k r q = coord k r (T q) := by sorry
