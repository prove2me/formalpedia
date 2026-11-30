-- Prove2me | Theorems.hex_b2.hex_c8.Thm_LateralTheory_E_LeafCoordsPf_conormal_retraction
-- name    : LateralTheory.E.LeafCoordsPf.conormal_retraction
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T20:32:16.848681+00:00
-- url     : https://prove2.me/theorems/b2c814fe-394f-580a-8ac1-d3bf08399d4d
-- title:
--   Leaf Coords Pf: conormal retraction
-- statement:
--   The Leaf Coords Pf construction uses the conormal retraction property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafCoordsPf.lean#L32-L39
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafCoordsPf.lean#L32-L39

import Definitions.hex_26.hex_57.Def_Development_EtaleCohomology_EtaleSheaves_LeafChartRingPf
import Definitions.hex_a0.hex_bf.Def_Development_EtaleCohomology_EtaleSheaves_LeafCoordsPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open LateralTheory LateralTheory.E LateralTheory.E.LeafCoordsPf
open LateralTheory.E.LeafChartRingPf
open scoped Pointwise

theorem LateralTheory.E.LeafCoordsPf.conormal_retraction {A B : Type} [CommRing A] [CommRing B] [Algebra A B] (I : Ideal B) (n m : ℕ)
    (hB : Algebra.IsStandardSmoothOfRelativeDimension n A B)
    (hBI : Algebra.IsStandardSmoothOfRelativeDimension m A (B ⧸ I)) :
    ∃ l, l ∘ₗ (KaehlerDifferential.kerCotangentToTensor A B (B ⧸ I)) = LinearMap.id := by sorry
