-- Prove2me | Theorems.hex_4f.hex_8e.Thm_GlobalTheory_GenericEq_exists_scal_mul_eq_zero
-- name    : GlobalTheory.GenericEq.exists_scal_mul_eq_zero
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T21:31:35.131612+00:00
-- url     : https://prove2.me/theorems/4f8ee923-d6b6-5435-b7fe-8d5b3fe87019
-- title:
--   Generic Eq: exists scal mul eq zero
-- statement:
--   The Generic Eq construction uses the exists scal mul eq zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DegenerationProofs/ExistsScalMulEqZero.lean#L103-L128
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DegenerationProofs/ExistsScalMulEqZero.lean#L103-L128

import Mathlib
import Definitions.hex_fd.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_IsIsoGenericOfDenseFibres
import Definitions.hex_cf.hex_26.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsIsAffineOpenDisjointImageOfIsConstructible
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_63.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsScalMulEqZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open TensorProduct
open GlobalTheory
open GlobalTheory.GenericEq
open GenericIso

theorem GlobalTheory.GenericEq.exists_scal_mul_eq_zero (R : Type) [CommRing R] [IsDomain R] [IsNoetherianRing R]
    (X : Over (Sp R)) [LocallyOfFiniteType X.hom] [QuasiCompact X.hom] (Sg : Set (Sp R))
    (hD : Dense Sg) (u : Γ(X.left, ⊤))
    (H : ∀ x ∈ Sg, ∃ (K : Type) (_ : Field K) (t : Sp K ⟶ Sp R), Set.range t = {x} ∧
      (pullback.fst X.hom t).appTop.hom u = 0) :
    ∃ a : R, a ≠ 0 ∧ Out.scal X.hom a * u = 0 := by sorry
