-- Prove2me | Theorems.hex_68.hex_b7.Thm_GlobalTheory_DiffSpan_exists_prod_of_ontoAt
-- name    : GlobalTheory.DiffSpan.exists_prod_of_ontoAt
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T22:56:13.438613+00:00
-- url     : https://prove2.me/theorems/68b74508-7c90-5627-a007-c695ad60cc06
-- title:
--   Diff Span: exists prod of onto At
-- statement:
--   The Diff Span construction uses the exists prod of onto At property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CubicalLineBundles/ISupRangeDifferentialEqTopOfJointlyOnto.lean#L90-L110
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CubicalLineBundles/ISupRangeDifferentialEqTopOfJointlyOnto.lean#L90-L110

import Mathlib
import Definitions.hex_18.hex_26.Def_Development_AbelianVarietyTheory_Definitions_CMLattices_ExistsIsThetaDegOfIsLocalModel
import Definitions.hex_72.hex_99.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_ExistsLinearOfIsMonHom
import Definitions.hex_be.hex_97.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_PolCountableAndTangentExt
import Definitions.hex_8a.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_PolFibreIdCompCancel
import Definitions.hex_ab.hex_41.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_ExistsUniqueDifferentialMonHomLieBasisStatement
import Definitions.hex_78.hex_63.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_SubsingletonPrimeSpectrum
import Definitions.hex_4b.hex_87.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsIsLieBasisBaseChange
import Definitions.hex_09.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_LieCombBaseChange
import Definitions.hex_ac.hex_23.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_ISupRangeDifferentialEqTopOfJointlyOnto
import Theorems.hex_9f.hex_03.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_Tri_prod

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.GeometryOfNumbersTheory
open scoped CategoryTheory.Obj
open GlobalTheory GlobalTheory.CM
noncomputable section
open GlobalTheory GlobalTheory.DiffSpan

theorem GlobalTheory.DiffSpan.exists_prod_of_ontoAt {R : Type} [CommRing R] {s : R →+* ℂ} {I : Type} {B : I → Over (Sp R)} {A : Over (Sp R)}
    [GrpObj A] {B' : I → Over (Sp ℂ)} {A' : Over (Sp ℂ)} [GrpObj A'] {f : ∀ i, B i ⟶ A} {f' : ∀ i, B' i ⟶ A'}
    {φ : A'.left ⟶ A.left} {ψ : ∀ i, (B' i).left ⟶ (B i).left} (hφ : IsGrpPullback A' A (spMap s) φ)
    (hψ : ∀ i, IsPullback (ψ i) (B' i).hom (B i).hom (spMap s)) (hf : ∀ i, (f' i).left ≫ φ = ψ i ≫ (f i).left)
    (h : OntoAt f (spMap s)) (y : 𝟙_ (Over (Sp ℂ)) ⟶ A') :
    ∃ (n : ℕ) (i : Fin n → I) (x : ∀ m, 𝟙_ (Over (Sp ℂ)) ⟶ B' (i m)),
      y = (List.ofFn fun m => x m ≫ f' (i m)).prod := by sorry
