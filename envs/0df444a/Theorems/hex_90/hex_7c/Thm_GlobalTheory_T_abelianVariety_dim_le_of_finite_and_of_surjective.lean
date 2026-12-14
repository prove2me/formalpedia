-- Prove2me | Theorems.hex_90.hex_7c.Thm_GlobalTheory_T_abelianVariety_dim_le_of_finite_and_of_surjective
-- name    : GlobalTheory.T.abelianVariety_dim_le_of_finite_and_of_surjective
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-12T12:41:29.777641+00:00
-- url     : https://prove2.me/theorems/907c1862-a337-5519-bdbb-23e98899a481
-- title:
--   T: abelian Variety dim le of finite and of surjective
-- statement:
--   The T construction uses the abelian Variety dim le of finite and of surjective property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AbelianVarietyDimLeOfFiniteAndOfSurjectiveStatement.lean#L10-L11
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AbelianVarietyDimLeOfFiniteAndOfSurjectiveStatement.lean#L10-L11

import Mathlib
import Definitions.hex_b1.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AbelianVarietyDimLeOfFiniteAndOfSurjective
import Definitions.hex_10.hex_56.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsDimEqOne
import Definitions.hex_f9.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AbelianVarietyDimLeOfFiniteAndOfSurjectiveStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.Obj CategoryTheory.MonObj TensorProduct
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.HTLat GlobalTheory.Published.AbVarRed GlobalTheory.CechPic GlobalTheory.AV GlobalTheory.AV.AbVar
attribute [local instance] Over.cartesianMonoidalCategory
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.abelianVariety_dim_le_of_finite_and_of_surjective : ∀ (K : Type) [Field K] (A B : AbVar K) (f : A ⟶ B), (IsFinite f.hom.left → A.dim ≤ B.dim) ∧ (Surjective f.hom.left → B.dim ≤ A.dim) := by sorry
