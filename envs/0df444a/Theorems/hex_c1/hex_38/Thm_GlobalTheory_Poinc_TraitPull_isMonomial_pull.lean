-- Prove2me | Theorems.hex_c1.hex_38.Thm_GlobalTheory_Poinc_TraitPull_isMonomial_pull
-- name    : GlobalTheory.Poinc.TraitPull.isMonomial_pull
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T09:57:00.785479+00:00
-- url     : https://prove2.me/theorems/c138e013-2d98-5501-96db-ae1f3ff94729
-- title:
--   Trait Pull: is Monomial pull
-- statement:
--   The Trait Pull construction uses the is Monomial pull property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsPullUnif.lean#L19-L33
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsPullUnif.lean#L19-L33

import Definitions.hex_cc.hex_b9.Def_Development_AbelianVarietyTheory_Definitions_Divisors_TorMatch
import Definitions.hex_52.hex_03.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TraitLatticesIsoFormsProportionalRamification
import Definitions.hex_2f.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TauCoordinateEqUnitMulPsiQuotient
import Definitions.hex_ed.hex_db.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsPsiCoordOfIsPsiCoord
import Definitions.hex_c6.hex_16.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsHeckeQuotientTriple
import Definitions.hex_f4.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPullUnif
import Theorems.hex_03.hex_1a.Thm_Formalism_BaseCaseIdentities_OrdGE_X

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.AnForm.R
open GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.ZM GlobalTheory.SiegelTor GlobalTheory.ZH
open scoped CategoryTheory.Obj
open GlobalTheory.Poinc GlobalTheory.Poinc.Eq8 Formalism.L2.Pj
open scoped TensorProduct
attribute [local instance] Over.cartesianMonoidalCategory
open Classical
noncomputable section
open GlobalTheory GlobalTheory.Poinc GlobalTheory.Poinc.TraitPull

theorem GlobalTheory.Poinc.TraitPull.isMonomial_pull {V R : Type} [CommRing V] [IsDomain V] [CommRing R] [IsDomain R]
    {Dg : DegPre V} {Dg' : DegPre R} {ϖ : V} {β : LinearMap.BilinForm ℤ Dg.X} (hm : IsMonomial Dg ![ϖ] ![β])
    (h : V →+* R) (ε : Dg'.X ≃+ Dg.X)
    (hc : ∀ y r, PsiCoord Dg (ε y) r → ∃ u : Rˣ, PsiCoord Dg' y (u * h r)) :
    IsMonomial Dg' ![h ϖ]
      ![β.compl₁₂ (ε : Dg'.X →+ Dg.X).toIntLinearMap (ε : Dg'.X →+ Dg.X).toIntLinearMap] := by sorry
