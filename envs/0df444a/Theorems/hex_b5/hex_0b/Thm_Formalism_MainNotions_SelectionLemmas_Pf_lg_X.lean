-- Prove2me | Theorems.hex_b5.hex_0b.Thm_Formalism_MainNotions_SelectionLemmas_Pf_lg_X
-- name    : Formalism.MainNotions.SelectionLemmas.Pf.lg_X
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T20:55:10.453405+00:00
-- url     : https://prove2.me/theorems/b50be82c-36ed-4495-8916-4e033059d5d2
-- title:
--   Pf: lg X
-- statement:
--   The Pf construction uses the lg X property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/SegmentDegree/ValuationLambdaFieldProperties.lean#L147-L157
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/SegmentDegree/ValuationLambdaFieldProperties.lean#L147-L157

import Definitions.hex_c5.hex_95.Def_Formalism_SharpRestriction_GrowthBounds_SegmentDegree_ColumnWordReductionOfFour
import Definitions.hex_9e.hex_0e.Def_Formalism_SharpRestriction_GrowthBounds_SegmentDegree_ValuationLambdaFieldProperties
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial
open Formalism Formalism.MainNotions Formalism.MainNotions.SelectionLemmas Formalism.MainNotions.SelectionLemmas.Pf
open Formalism.MainNotions.G Formalism.MainNotions.SelectionLemmas Formalism.MainNotions.G.Joints.StandardMonomialSpace
variable (D : Formalism.BasicNotions.D7) (hV : Formalism.MainNotions.CovariantDegrees.ValuationsAdditive D) {R : Type} [Field R] {n : ℕ} [NeZero n] (S : Set ℤ)
include hV
omit hV

theorem Formalism.MainNotions.SelectionLemmas.Pf.lg_X (v : ℤ × Fin n) :
    lam1S LZ S (X v : MvPolynomial (ℤ × Fin n) R) ≤ (((if Even v.1 then 1 else 0 : ℤ)) : WithBot ℤ) := by sorry
