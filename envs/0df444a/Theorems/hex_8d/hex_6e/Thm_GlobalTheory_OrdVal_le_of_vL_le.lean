-- Prove2me | Theorems.hex_8d.hex_6e.Thm_GlobalTheory_OrdVal_le_of_vL_le
-- name    : GlobalTheory.OrdVal.le_of_vL_le
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T01:21:04.460016+00:00
-- url     : https://prove2.me/theorems/8d6e9304-6c10-4ffb-b8ba-ecad8385ec38
-- title:
--   Ord Val: le of v L le
-- statement:
--   The Ord Val construction uses the le of v L le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/HeightProofs/ValuationEqOrdAndEqZero.lean#L61-L77
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/HeightProofs/ValuationEqOrdAndEqZero.lean#L61-L77

import Mathlib
import Definitions.hex_d5.hex_a9.Def_Formalism_LocalToGlobal_ProjectiveLattices_LocRingPf
import Definitions.hex_19.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_ValuationEqOrdAndEqZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.WeightAlgebra Formalism.MainNotions.Gaps.EtaleWeightGaps Formalism.L2.Pj
open scoped TensorProduct
open GlobalTheory GlobalTheory.OrdVal
variable {O A : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [CommRing A] [Algebra O A]

theorem GlobalTheory.OrdVal.le_of_vL_le (u : AddValuation A (WithTop ℤ)) (hu : ∀ a : ↥(As O A), 0 ≤ u (a : A))
    (ζ : Pts O A) [IsDVRAt ζ] (hζ : ∀ a : ↥(As O A), a ∉ ζ.asIdeal → u (a : A) = 0)
    {a b : ↥(As O A)} (hab : vL ζ a ≤ vL ζ b) : u (a : A) ≤ u (b : A) := by sorry
