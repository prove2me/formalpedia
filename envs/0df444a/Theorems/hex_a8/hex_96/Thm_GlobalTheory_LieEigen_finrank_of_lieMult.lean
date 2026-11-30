-- Prove2me | Theorems.hex_a8.hex_96.Thm_GlobalTheory_LieEigen_finrank_of_lieMult
-- name    : GlobalTheory.LieEigen.finrank_of_lieMult
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T08:24:10.818243+00:00
-- url     : https://prove2.me/theorems/a896e5cc-6aeb-5043-84aa-49cdbc867118
-- title:
--   Lie Eigen: finrank of lie Mult
-- statement:
--   The Lie Eigen construction uses the finrank of lie Mult property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/UnitaryExistence/ExistsIsLieBasisEigen.lean#L199-L238
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/UnitaryExistence/ExistsIsLieBasisEigen.lean#L199-L238

import Mathlib
import Definitions.hex_e0.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsHolPeriods
import Definitions.hex_58.hex_d6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HeckeKer
import Definitions.hex_5b.hex_a2.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_FlagBasis
import Definitions.hex_db.hex_7c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_SabComp
import Definitions.hex_86.hex_31.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_EigLatBasis
import Definitions.hex_3c.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_SecBaseChangeAnySt
import Definitions.hex_ac.hex_43.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SemiabelianSchemes_Biextensions_CubicalExtendsSt
import Definitions.hex_4b.hex_87.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsIsLieBasisBaseChange
import Definitions.hex_1a.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_ReductionSurjectiveOfIsNilpotent
import Definitions.hex_6b.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsPushEquiv
import Definitions.hex_a7.hex_22.Def_Development_AbelianVarietyTheory_Proofs_HermitianTraceForms_ExistsIsComplEigenSubOfValuationRing
import Definitions.hex_8a.hex_36.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsIsLieBasisEigen
import Theorems.hex_e9.hex_d1.Thm_P2M_GlobalTheory_flat_spanBaseChange_inf_subspace__a8d93c9fa254

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry NumberField
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.LieEigen
open ReciprocityTheory.ChartRestriction.G.Chart (prodPts scaleD)

theorem GlobalTheory.LieEigen.finrank_of_lieMult {S : Scheme.{0}} {G : Over S} [GrpObj G] {k : Type} [Field k]
    {G' : Over (Sp k)} [GrpObj G'] [IsCommMonObj G'] {x : Sp k ⟶ S} {φ : G'.left ⟶ G.left}
    (h : IsGrpPullback G' G x φ) {n : ℕ} {v : Fin n → (epsR k ⟶ G')} (hv : IsLieBasis v)
    {O : Type} [CommRing O] {act : OAct O G} {act' : OAct O G'}
    (ha : ∀ a, (act'.act a).left ≫ φ = φ ≫ (act.act a).left)
    {ρ : O →+* Module.End k (Fin n → k)} (hρ : ∀ a c, prodPts (ρ a c) v = prodPts c v ≫ act'.act a)
    {τ : O →+* k} {N : ℕ} (hN : LieMult act x τ N) :
    Module.finrank k (EigenSplit.eigenSub ρ τ) = N := by sorry
