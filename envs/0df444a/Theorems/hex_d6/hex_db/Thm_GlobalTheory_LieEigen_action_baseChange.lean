-- Prove2me | Theorems.hex_d6.hex_db.Thm_GlobalTheory_LieEigen_action_baseChange
-- name    : GlobalTheory.LieEigen.action_baseChange
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T08:24:54.984233+00:00
-- url     : https://prove2.me/theorems/d6dbd44e-fc4b-57c3-8bdf-1ef8af333f11
-- title:
--   Lie Eigen: action base Change
-- statement:
--   The Lie Eigen construction uses the action base Change property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/UnitaryExistence/ExistsIsLieBasisEigen.lean#L180-L191
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/UnitaryExistence/ExistsIsLieBasisEigen.lean#L180-L191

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
import Theorems.hex_44.hex_66.Thm_GlobalTheory_SqZero_comp_lieExp
import Theorems.hex_32.hex_00.Thm_GlobalTheory_SqZero_lieExp_add
import Theorems.hex_3d.hex_b8.Thm_GlobalTheory_SqZero_lieExp_congr
import Theorems.hex_0b.hex_51.Thm_GlobalTheory_SqZero_prodPts_eq_lieExp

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
open ReciprocityTheory.ChartRestriction.G.Chart (prodPts scaleD dualMapR)
open GlobalTheory.SqZero (prodPts_eq_lieExp lieExp_add comp_lieExp lieExp_congr)
variable {R : Type} [CommRing R] {G : Over (Sp R)} [GrpObj G] [IsCommMonObj G] {n : ℕ}
  {v : Fin n → (epsR R ⟶ G)}
variable {R' : Type} [CommRing R'] {G' : Over (Sp R')} [GrpObj G'] [IsCommMonObj G']
  {v' : Fin n → (epsR R' ⟶ G')} {f : R →+* R'} {φ : G'.left ⟶ G.left}

theorem GlobalTheory.LieEigen.action_baseChange (h : IsGrpPullback G' G (spMap f) φ) (hb : IsLieBasis v')
    (hv' : ∀ i, (v' i).left ≫ φ = spMap (dualMapR f) ≫ (v i).left)
    {O : Type} [CommRing O] {act : OAct O G} {act' : OAct O G'}
    (ha : ∀ a, (act'.act a).left ≫ φ = φ ≫ (act.act a).left)
    {ρ : O →+* Module.End R (Fin n → R)} (hρ : ∀ a c, prodPts (ρ a c) v = prodPts c v ≫ act.act a)
    {ρ' : O →+* Module.End R' (Fin n → R')}
    (hρ' : ∀ a c, prodPts (ρ' a c) v' = prodPts c v' ≫ act'.act a) (a : O) (c : Fin n → R) :
    f ∘ ρ a c = ρ' a (f ∘ c) := by sorry
