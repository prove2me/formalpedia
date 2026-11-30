-- Prove2me | Theorems.hex_cb.hex_37.Thm_Formalism_MainNotions_SelectionLemmas_Pf_lg_C
-- name    : Formalism.MainNotions.SelectionLemmas.Pf.lg_C
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T12:59:42.232855+00:00
-- url     : https://prove2.me/theorems/cb37464b-bbe9-53eb-9daf-dd15443d6793
-- title:
--   Pf: lg C
-- statement:
--   The Pf construction uses the lg C property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/SegmentDegree/ValuationLambdaFieldProperties.lean#L78-L81
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/SegmentDegree/ValuationLambdaFieldProperties.lean#L78-L81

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

theorem Formalism.MainNotions.SelectionLemmas.Pf.lg_C (c : R) : lam1S LZ S (C c : MvPolynomial (ℤ × Fin n) R) ≤ ((0 : ℤ) : WithBot ℤ) := by sorry
