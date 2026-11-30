-- Prove2me | Theorems.hex_4c.hex_df.Thm_GlobalTheory_LieCovol_det_of_key
-- name    : GlobalTheory.LieCovol.det_of_key
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T00:32:11.996933+00:00
-- url     : https://prove2.me/theorems/4cdf7e01-39c7-5283-b9c5-66e20978c0f2
-- title:
--   Lie Covol: det of key
-- statement:
--   The Lie Covol construction uses the det of key property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/GramUnipotentLieLatticeDomainVolumeBound.lean#L393-L396
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/GramUnipotentLieLatticeDomainVolumeBound.lean#L393-L396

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
variable {K : Type} [Field K] {N : ℕ}

theorem GlobalTheory.LieCovol.det_of_key {n κ : Type} [Fintype n] [DecidableEq n] [LinearOrder κ] (M : Matrix n n K) (k : n → κ)
    (hk : Function.Injective k) (h : ∀ i j, k j < k i → M i j = 0) : M.det = ∏ i, M i i := by sorry
