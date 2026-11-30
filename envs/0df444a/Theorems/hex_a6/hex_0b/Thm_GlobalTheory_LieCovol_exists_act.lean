-- Prove2me | Theorems.hex_a6.hex_0b.Thm_GlobalTheory_LieCovol_exists_act
-- name    : GlobalTheory.LieCovol.exists_act
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T00:31:46.379044+00:00
-- url     : https://prove2.me/theorems/a60b46cd-f6cd-5d72-bbd6-41a95ebf8b85
-- title:
--   Lie Covol: exists act
-- statement:
--   The Lie Covol construction uses the exists act property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/GramUnipotentLieLatticeDomainVolumeBound.lean#L55-L73
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/GramUnipotentLieLatticeDomainVolumeBound.lean#L55-L73

import Mathlib
import Definitions.hex_cb.hex_70.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_OfRoots
import Definitions.hex_a2.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_GramUnipotentStabilizerBruhatCellConjRoot
import Definitions.hex_84.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_TranslatedLatticeAtInfinityFullCovolumeDual
import Definitions.hex_72.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_GramUnipotentLieLatticeDomainVolumeBound
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Module Matrix Formalism.MainNotions.S GlobalTheory.LoopV MeasureTheory
open scoped ENNReal Classical
noncomputable section
open GlobalTheory GlobalTheory.LieCovol

theorem GlobalTheory.LieCovol.exists_act (ι : Type) [Fintype ι] (R : Type) [Fintype R] [DecidableEq R] (M : ι → Matrix R R ℂ) (hM : ∀ v, (M v).det = 1) :
    ∃ Φ : (ι → R → ℂ) ≃L[ℝ] (ι → R → ℂ), MeasurePreserving Φ volume volume ∧ ∀ c v, Φ c v = M v *ᵥ c v := by sorry
