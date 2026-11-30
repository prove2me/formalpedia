-- Prove2me | Theorems.hex_78.hex_fb.Thm_GlobalTheory_Amp_Iwa_sg_sq
-- name    : GlobalTheory.Amp.Iwa.sg_sq
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T21:15:07.677908+00:00
-- url     : https://prove2.me/theorems/78fb1498-0858-56c1-ac84-0fa5792ad1fe
-- title:
--   Iwa: sg sq
-- statement:
--   The Iwa construction uses the sg sq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/IwasawaDecompositionIsotropicFlag.lean#L136-L137
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/IwasawaDecompositionIsotropicFlag.lean#L136-L137

import Mathlib
import Definitions.hex_83.hex_1e.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_BlockAnti
import Definitions.hex_6a.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsotropicLeviEmbeddingHomomorphismProperties
import Definitions.hex_68.hex_29.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsotropicStabilizerRadicalStructure
import Definitions.hex_e6.hex_20.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IwasawaDecompositionIsotropicFlag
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
open GlobalTheory GlobalTheory.Amp GlobalTheory.Amp.Iwa
open Rad
variable {k r : ℕ}

theorem GlobalTheory.Amp.Iwa.sg_sq (j : Fin (k + 1)) : sg k j * sg k j = 1 := by sorry
