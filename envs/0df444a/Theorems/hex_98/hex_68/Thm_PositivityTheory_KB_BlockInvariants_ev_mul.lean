-- Prove2me | Theorems.hex_98.hex_68.Thm_PositivityTheory_KB_BlockInvariants_ev_mul
-- name    : PositivityTheory.KB.BlockInvariants.ev_mul
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T16:18:21.809763+00:00
-- url     : https://prove2.me/theorems/9868e31b-14bd-588c-9802-273badc6930f
-- title:
--   Block Invariants: ev mul
-- statement:
--   The Block Invariants construction uses the ev mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LiteratureResults/KTheoryStability/ReductionBoundsTorsion/PermutationSigns/SimplexCompact.lean#L290-L293
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LiteratureResults/KTheoryStability/ReductionBoundsTorsion/PermutationSigns/SimplexCompact.lean#L290-L293

import Definitions.hex_e5.hex_19.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_PermutationSigns_PadMHerm
import Definitions.hex_6e.hex_24.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_PermutationSigns_SimplexCompact
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Matrix MeasureTheory UpperTheory.V.KT UpperTheory.V.KL
open PositivityTheory PositivityTheory.KB PositivityTheory.KB.BlockInvariants
variable {L : Type} [Field L] [NumberField L] {N : ℕ}

theorem PositivityTheory.KB.BlockInvariants.ev_mul {G H Y : Type} [Group G] [Group H] [MulAction H Y] (ρ : G →* H) {m : ℕ}
    (c : ℝ) (F : (Fin (m + 1) → Y) → ℝ) (y : Y) (z : Chn G m) :
    ev ρ (fun p => c * F p) y z = c * ev ρ F y z := by sorry
