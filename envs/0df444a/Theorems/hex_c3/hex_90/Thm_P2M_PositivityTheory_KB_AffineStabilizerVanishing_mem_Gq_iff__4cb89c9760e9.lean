-- Prove2me | Theorems.hex_c3.hex_90.Thm_P2M_PositivityTheory_KB_AffineStabilizerVanishing_mem_Gq_iff__4cb89c9760e9
-- name    : P2M_PositivityTheory_KB_AffineStabilizerVanishing_mem_Gq_iff__4cb89c9760e9
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T16:18:12.506397+00:00
-- url     : https://prove2.me/theorems/c3902adf-250c-5fba-983e-43749e70db19
-- title:
--   P2 M Positivity Theory KB Affine Stabilizer Vanishing mem Gq iff  4cb89c9760e9: P2 M Positivity Theory KB Affine Stabilizer Vanishing mem Gq iff  4cb89c9760e9
-- statement:
--   The P2 M Positivity Theory KB Affine Stabilizer Vanishing mem Gq iff  4cb89c9760e9 construction uses the P2 M Positivity Theory KB Affine Stabilizer Vanishing mem Gq iff  4cb89c9760e9 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LiteratureResults/KTheoryStability/ReductionBoundsTorsion/HeckeDoubleCosets/PermMatrixMulApply.lean#L55-L69
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LiteratureResults/KTheoryStability/ReductionBoundsTorsion/HeckeDoubleCosets/PermMatrixMulApply.lean#L55-L69

import Definitions.hex_1b.hex_d6.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_HeckeDoubleCosets_PHeckeFormal
import Definitions.hex_97.hex_80.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_HeckeDoubleCosets_PermMatrixMulApply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Matrix UpperTheory.V.KT UpperTheory.V.KL
open PositivityTheory PositivityTheory.KB PositivityTheory.KB.AffineStabilizerVanishing
open PositivityTheory.KB
variable {L : Type} [Field L] [NumberField L]

theorem P2M_PositivityTheory_KB_AffineStabilizerVanishing_mem_Gq_iff__4cb89c9760e9 (N : ℕ) (π : 𝓞 L) (hπ : π ≠ 0) (γ : Gm L N) :
    γ ∈ Gq (toK L N) (qel L N π hπ) ↔ ∃ δ : Gm L N, toK L N δ * qel L N π hπ = qel L N π hπ * toK L N γ := by sorry

alias «PositivityTheory».«KB».«AffineStabilizerVanishing».«mem_Gq_iff'» := P2M_PositivityTheory_KB_AffineStabilizerVanishing_mem_Gq_iff__4cb89c9760e9
