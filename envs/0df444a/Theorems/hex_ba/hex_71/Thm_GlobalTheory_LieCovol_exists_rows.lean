-- Prove2me | Theorems.hex_ba.hex_71.Thm_GlobalTheory_LieCovol_exists_rows
-- name    : GlobalTheory.LieCovol.exists_rows
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T00:31:00.841871+00:00
-- url     : https://prove2.me/theorems/ba710dfb-9a7e-53fc-b7c6-5c79db182622
-- title:
--   Lie Covol: exists rows
-- statement:
--   The Lie Covol construction uses the exists rows property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/GramUnipotentLieLatticeDomainVolumeBound.lean#L333-L355
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/GramUnipotentLieLatticeDomainVolumeBound.lean#L333-L355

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

theorem GlobalTheory.LieCovol.exists_rows {K : Type} [Field K] {P S : Type} [Fintype P] [Fintype S] [DecidableEq S] (β : Matrix P S K)
    (h : Function.Injective β.mulVec) : ∃ e : S → P, (β.submatrix e id).det ≠ 0 := by sorry
