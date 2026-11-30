-- Prove2me | Theorems.hex_60.hex_12.Thm_LateralTheory_E_LeafCoordsPointResPf_delta_injective
-- name    : LateralTheory.E.LeafCoordsPointResPf.delta_injective
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T21:02:40.638162+00:00
-- url     : https://prove2.me/theorems/60120fb5-8493-5cac-8bdc-bc34daf664f9
-- title:
--   Leaf Coords Point Res Pf: delta injective
-- statement:
--   The Leaf Coords Point Res Pf construction uses the delta injective property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafCoordsPointResPfDelta.lean#L40-L70
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafCoordsPointResPfDelta.lean#L40-L70

import Definitions.hex_d0.hex_7b.Def_Development_EtaleCohomology_EtaleSheaves_LeafCoordsPointResPf
import Definitions.hex_f6.hex_13.Def_Development_EtaleCohomology_EtaleSheaves_LeafCoordsPointResPfDelta
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open LateralTheory LateralTheory.E LateralTheory.E.LeafCoordsPointResPf
open LateralTheory.E.LeafCoordsPf LateralTheory.E.LeafCoordsPointPf
open scoped TensorProduct
variable {A B : Type} [CommRing A] [CommRing B] [Algebra A B] (I : Ideal B) (P : Ideal B) [P.IsPrime]

theorem LateralTheory.E.LeafCoordsPointResPf.delta_injective (n m : ℕ) (hB : Algebra.IsStandardSmoothOfRelativeDimension n A B)
    (hBI : Algebra.IsStandardSmoothOfRelativeDimension m A (B ⧸ I)) (hIP : I ≤ P) :
    Function.Injective (delta (A := A) I P hIP) := by sorry
