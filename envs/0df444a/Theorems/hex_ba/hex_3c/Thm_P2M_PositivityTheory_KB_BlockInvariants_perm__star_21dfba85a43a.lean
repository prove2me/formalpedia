-- Prove2me | Theorems.hex_ba.hex_3c.Thm_P2M_PositivityTheory_KB_BlockInvariants_perm__star_21dfba85a43a
-- name    : P2M_PositivityTheory_KB_BlockInvariants_perm__star_21dfba85a43a
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T15:58:16.434181+00:00
-- url     : https://prove2.me/theorems/ba3cfe9e-2b19-5500-ab01-5fa90161f0cf
-- title:
--   P2 M Positivity Theory KB Block Invariants perm  star 21dfba85a43a: P2 M Positivity Theory KB Block Invariants perm  star 21dfba85a43a
-- statement:
--   The P2 M Positivity Theory KB Block Invariants perm  star 21dfba85a43a construction uses the P2 M Positivity Theory KB Block Invariants perm  star 21dfba85a43a property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LiteratureResults/KTheoryStability/ReductionBoundsTorsion/PermutationSigns/PlacePermOperatorBicommutantSpan.lean#L123-L138
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LiteratureResults/KTheoryStability/ReductionBoundsTorsion/PermutationSigns/PlacePermOperatorBicommutantSpan.lean#L123-L138

import Definitions.hex_f7.hex_4b.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_PermutationSigns_MatDefs
import Definitions.hex_ab.hex_61.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_PermutationSigns_PlacePermOperatorBicommutantSpan
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix
open PositivityTheory PositivityTheory.KB PositivityTheory.KB.BlockInvariants
open WeightOneEmbedding
variable {W : Type} [Fintype W] [DecidableEq W] {m q : ℕ}

theorem P2M_PositivityTheory_KB_BlockInvariants_perm__star_21dfba85a43a (σ : Equiv.Perm (Fin q)) (w : Fin q → W) :
    (perm' (m := m) σ w)ᴴ = perm' σ⁻¹ (w ∘ σ) := by sorry

alias «PositivityTheory».«KB».«BlockInvariants».«perm'_star» := P2M_PositivityTheory_KB_BlockInvariants_perm__star_21dfba85a43a
