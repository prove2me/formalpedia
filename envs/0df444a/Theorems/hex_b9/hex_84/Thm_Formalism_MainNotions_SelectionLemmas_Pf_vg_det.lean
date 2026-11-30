-- Prove2me | Theorems.hex_b9.hex_84.Thm_Formalism_MainNotions_SelectionLemmas_Pf_vg_det
-- name    : Formalism.MainNotions.SelectionLemmas.Pf.vg_det
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T20:45:41.19292+00:00
-- url     : https://prove2.me/theorems/b9848893-ee72-52df-936f-8b7f67375cd9
-- title:
--   Pf: vg det
-- statement:
--   The Pf construction uses the vg det property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/SegmentDegree/ValuationLambdaFieldProperties.lean#L159-L174
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/SegmentDegree/ValuationLambdaFieldProperties.lean#L159-L174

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

theorem Formalism.MainNotions.SelectionLemmas.Pf.vg_det (y : Fin n → ℤ) (hy : ∀ i, Even (y i)) :
    ((0 : ℤ) : WithTop ℤ) ≤
      valS LZ S (Matrix.det (Matrix.of fun a b : Fin n => (X (y a, b) : MvPolynomial (ℤ × Fin n) R))) := by sorry
