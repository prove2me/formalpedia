-- Prove2me | Theorems.hex_4d.hex_92.Thm_GlobalTheory_Amp_OnePiece_mem_GG_of_mul
-- name    : GlobalTheory.Amp.OnePiece.mem_GG_of_mul
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T11:58:03.658052+00:00
-- url     : https://prove2.me/theorems/4d922b80-9b00-58b6-9c9a-9e79123be33f
-- title:
--   One Piece: mem GG of mul
-- statement:
--   The One Piece construction uses the mem GG of mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/AmplitudeOneSideUnfolding.lean#L46-L53
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/AmplitudeOneSideUnfolding.lean#L46-L53

import Mathlib
import Definitions.hex_83.hex_1e.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_BlockAnti
import Definitions.hex_46.hex_6d.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_ExistsIsFolnerUWset
import Definitions.hex_3f.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_UnimodularBesselSubgroupsUWNStatement
import Definitions.hex_a3.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HcTypeWIrreducibleAndSchurAverageStatement
import Definitions.hex_ea.hex_34.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_AmplitudeOneSideUnfolding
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
open GlobalTheory GlobalTheory.Amp GlobalTheory.Amp.OnePiece
variable {k r : ℕ}

theorem GlobalTheory.Amp.OnePiece.mem_GG_of_mul {s x : Mat k r} (hs : s ∈ GG k r) (h : s * x ∈ GG k r) : x ∈ GG k r := by sorry
