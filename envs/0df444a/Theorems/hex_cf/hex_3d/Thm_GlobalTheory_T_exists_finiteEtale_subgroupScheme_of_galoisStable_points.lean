-- Prove2me | Theorems.hex_cf.hex_3d.Thm_GlobalTheory_T_exists_finiteEtale_subgroupScheme_of_galoisStable_points
-- name    : GlobalTheory.T.exists_finiteEtale_subgroupScheme_of_galoisStable_points
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T13:14:50.953928+00:00
-- url     : https://prove2.me/theorems/cf3d2efe-e4d4-5321-8cb8-25b96214c557
-- title:
--   T: exists finite Etale subgroup Scheme of galois Stable points
-- statement:
--   The T construction uses the exists finite Etale subgroup Scheme of galois Stable points property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsFiniteEtaleSubgroupSchemeOfGaloisStablePoiStatement.lean#L10-L11
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsFiniteEtaleSubgroupSchemeOfGaloisStablePoiStatement.lean#L10-L11

import Mathlib
import Definitions.hex_35.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFiniteEtaleSubgroupSchemeOfGaloisStablePoi
import Definitions.hex_10.hex_56.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsDimEqOne
import Definitions.hex_bc.hex_48.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFiniteEtaleSubgroupSchemeOfGaloisStablePoiStatement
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

theorem GlobalTheory.T.exists_finiteEtale_subgroupScheme_of_galoisStable_points : ∀ (K : Type) [Field K] (A : AbVar K) (G : Subgroup A.Pt), Finite G → ((Nat.card G : ℕ) : K) ≠ 0 → (∀ (σ : Gal K) (x : A.Pt), x ∈ G → galPts A.X σ x ∈ G) → ∃ (H : Over (Sp K)) (_ : GrpObj H) (i : H ⟶ A.X), IsMonHom i ∧ Mono i ∧ IsFinite H.hom ∧ Etale H.hom ∧ ∀ x : A.Pt, x ∈ G ↔ ∃ y, y ≫ i = x := by sorry
