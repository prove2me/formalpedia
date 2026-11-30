-- Prove2me | Theorems.hex_50.hex_f7.Thm_GlobalTheory_Amp_NCoord_uEmb_inv_mul
-- name    : GlobalTheory.Amp.NCoord.uEmb_inv_mul
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T13:12:28.739413+00:00
-- url     : https://prove2.me/theorems/50f79914-0845-4bf3-a682-8a0e3329c507
-- title:
--   NCoord: u Emb inv mul
-- statement:
--   The NCoord construction uses the u Emb inv mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/UnipotentLeviRadicalCoordsHomeomorph.lean#L241-L248
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/UnipotentLeviRadicalCoordsHomeomorph.lean#L241-L248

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

theorem GlobalTheory.Amp.NCoord.uEmb_inv_mul (x : UT r → ℂ) : uEmb k r (upper x)⁻¹ * uEmb k r (upper x) = 1 ∧
    uEmb k r (upper x) * uEmb k r (upper x)⁻¹ = 1 ∧ uEmb k r (upper x)⁻¹ ∈ Nset k r := by sorry
