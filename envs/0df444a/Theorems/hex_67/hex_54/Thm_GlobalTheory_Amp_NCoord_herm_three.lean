-- Prove2me | Theorems.hex_67.hex_54.Thm_GlobalTheory_Amp_NCoord_herm_three
-- name    : GlobalTheory.Amp.NCoord.herm_three
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T21:17:10.690136+00:00
-- url     : https://prove2.me/theorems/6754748e-3a33-54ef-80bd-a387ff101532
-- title:
--   NCoord: herm three
-- statement:
--   The NCoord construction uses the herm three property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/UnipotentLeviRadicalCoordsHomeomorph.lean#L72-L77
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/UnipotentLeviRadicalCoordsHomeomorph.lean#L72-L77

import Mathlib
import Definitions.hex_83.hex_1e.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_BlockAnti
import Definitions.hex_6a.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsotropicLeviEmbeddingHomomorphismProperties
import Definitions.hex_68.hex_29.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsotropicStabilizerRadicalStructure
import Definitions.hex_16.hex_2d.Def_Formalism_FormalDegreeBessel_FinalG
import Definitions.hex_96.hex_21.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_UnipotentLeviRadicalCoordsHomeomorph
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Formalism.QuantumDeterminants Formalism.MainNotions.S GlobalTheory.SgInf GlobalTheory.Amp
open scoped InnerProductSpace ENNReal
open GlobalTheory GlobalTheory.Amp GlobalTheory.Amp.NCoord
variable {k r : ℕ}

theorem GlobalTheory.Amp.NCoord.herm_three (v w : Fin (2 * r + k + 1) → ℂ) : herm (Hpk k r) v w =
    ∑ a, star (w (eI k r a)) * v (esI k r a) + herm (Hb k) (fun l => v (wI k r l)) (fun l => w (wI k r l)) +
      ∑ a, star (w (esI k r a)) * v (eI k r a) := by sorry
