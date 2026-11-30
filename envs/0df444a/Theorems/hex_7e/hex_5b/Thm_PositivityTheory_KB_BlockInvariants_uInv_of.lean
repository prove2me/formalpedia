-- Prove2me | Theorems.hex_7e.hex_5b.Thm_PositivityTheory_KB_BlockInvariants_uInv_of
-- name    : PositivityTheory.KB.BlockInvariants.uInv_of
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T16:18:07.779498+00:00
-- url     : https://prove2.me/theorems/7e5b4962-e44f-5a05-85d8-b1b16991bca8
-- title:
--   Block Invariants: u Inv of
-- statement:
--   The Block Invariants construction uses the u Inv of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LiteratureResults/KTheoryStability/ReductionBoundsTorsion/PermutationSigns/SimplexCompact.lean#L126-L132
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LiteratureResults/KTheoryStability/ReductionBoundsTorsion/PermutationSigns/SimplexCompact.lean#L126-L132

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

theorem PositivityTheory.KB.BlockInvariants.uInv_of {q : ℕ} {ω : Form (HS L N) q} (hω : ∀ g, FInv ω g) : UInv (ω (one L N).1) := by sorry
