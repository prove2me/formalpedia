-- Prove2me | Theorems.hex_b4.hex_7e.Thm_GlobalTheory_SnMass_NEntry_entries_mp
-- name    : GlobalTheory.SnMass.NEntry.entries_mp
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T04:13:03.810995+00:00
-- url     : https://prove2.me/theorems/b47e7f23-deb6-5481-8ef4-0c4e3b18f138
-- title:
--   NEntry: entries mp
-- statement:
--   The NEntry construction uses the entries mp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/HaarLieNilpotentCoordinates.lean#L237-L246
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/HaarLieNilpotentCoordinates.lean#L237-L246

import Mathlib
import Definitions.hex_7b.hex_88.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_NCoords
import Definitions.hex_96.hex_21.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_UnipotentLeviRadicalCoordsHomeomorph
import Definitions.hex_02.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_FlagUnipotentLebesgueMeasureIsHaarOn
import Definitions.hex_88.hex_85.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HaarLieIsHaarOnUnipotentRadicalStatement
import Definitions.hex_78.hex_21.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HaarLieNilpotentEqLebesgueStatement
import Definitions.hex_0d.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HaarLieNilpotentCoordinates
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Formalism.QuantumDeterminants Formalism.MainNotions.S GlobalTheory.SgInf GlobalTheory.Amp GlobalTheory.SnMass
open scoped ENNReal
open GlobalTheory GlobalTheory.SnMass GlobalTheory.SnMass.NEntry
variable {k r : ℕ}

theorem GlobalTheory.SnMass.NEntry.entries_mp : MeasurePreserving
    (fun q : (UT r → ℂ) × PPar k r => nCoords k r (Matrix.of.symm (NHaar.coord k r q))) volume volume := by sorry
