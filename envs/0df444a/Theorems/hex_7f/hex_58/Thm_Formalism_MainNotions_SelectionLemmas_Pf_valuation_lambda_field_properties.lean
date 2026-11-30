-- Prove2me | Theorems.hex_7f.hex_58.Thm_Formalism_MainNotions_SelectionLemmas_Pf_valuation_lambda_field_properties
-- name    : Formalism.MainNotions.SelectionLemmas.Pf.valuation_lambda_field_properties
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T11:48:31.314571+00:00
-- url     : https://prove2.me/theorems/7f58ce81-de0c-58d5-bc43-875f81668909
-- title:
--   Pf: valuation lambda field properties
-- statement:
--   The Pf construction uses the valuation lambda field properties property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/SegmentDegree/ValuationLambdaFieldProperties.lean#L13-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/SegmentDegree/ValuationLambdaFieldProperties.lean#L13-L24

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

theorem Formalism.MainNotions.SelectionLemmas.Pf.valuation_lambda_field_properties (D : Formalism.BasicNotions.D7) (h : Formalism.MainNotions.CovariantDegrees.ValuationsAdditive D) (R : Type) [Field R] (ι : Type) (n : ℕ) [NeZero n]
    (LL : Letters ι) (S : Set ι) (F G : MvPolynomial (ι × Fin n) R) :
    valS LL S (F * G) = valS LL S F + valS LL S G ∧ min (valS LL S F) (valS LL S G) ≤ valS LL S (F + G) ∧
      lam1S LL S (F * G) = lam1S LL S F + lam1S LL S G ∧
      lam1S LL S (F + G) ≤ max (lam1S LL S F) (lam1S LL S G) := by sorry
