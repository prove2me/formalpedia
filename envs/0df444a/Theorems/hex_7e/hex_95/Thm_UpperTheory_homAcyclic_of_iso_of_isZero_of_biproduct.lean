-- Prove2me | Theorems.hex_7e.hex_95.Thm_UpperTheory_homAcyclic_of_iso_of_isZero_of_biproduct
-- name    : UpperTheory.homAcyclic_of_iso_of_isZero_of_biproduct
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T19:53:09.874945+00:00
-- url     : https://prove2.me/theorems/7e95392b-029a-532b-ba82-dcb2548c30f3
-- title:
--   Upper Theory: hom Acyclic of iso of is Zero of biproduct
-- statement:
--   The Upper Theory construction uses the hom Acyclic of iso of is Zero of biproduct property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CommutativeAlgebra/HomAcyclicOfIsoOfIsZeroOfBiproduct.lean#L71-L112
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CommutativeAlgebra/HomAcyclicOfIsoOfIsZeroOfBiproduct.lean#L71-L112

import Mathlib
import Definitions.hex_b2.hex_f8.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_EtaleCohomology_CompLeft
import Definitions.hex_6e.hex_94.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_HomAcyclicOfIsoOfIsZeroOfBiproduct
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC CochainComplex CochainComplex.HomComplex
open LateralTheory.E.EtaleTopologySheaves LateralTheory.E.LeafGhostCut UpperTheory.Et.Loc
open UpperTheory.AdditiveHomTwist ZeroObject

theorem UpperTheory.homAcyclic_of_iso_of_isZero_of_biproduct :
    ∀ (q : ℕ) (B : Scheme.{0}), (∀ P P' : B.Etale ⥤ Shv (ZMod q), Nonempty (P ≅ P') → Good P → Good P') ∧ (∀ P : B.Etale ⥤ Shv (ZMod q), (∀ U, IsZero (P.obj U)) → Good P) ∧ ∀ (P P₁ P₂ : B.Etale ⥤ Shv (ZMod q)) (i₁ : P₁ ⟶ P) (r₁ : P ⟶ P₁) (i₂ : P₂ ⟶ P) (r₂ : P ⟶ P₂), i₁ ≫ r₁ = 𝟙 _ → i₂ ≫ r₂ = 𝟙 _ → i₁ ≫ r₂ = 0 → i₂ ≫ r₁ = 0 → r₁ ≫ i₁ + r₂ ≫ i₂ = 𝟙 _ → Good P₁ → Good P₂ → Good P := by sorry
