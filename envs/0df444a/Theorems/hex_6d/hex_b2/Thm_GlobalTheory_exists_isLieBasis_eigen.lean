-- Prove2me | Theorems.hex_6d.hex_b2.Thm_GlobalTheory_exists_isLieBasis_eigen
-- name    : GlobalTheory.exists_isLieBasis_eigen
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T08:24:40.549622+00:00
-- url     : https://prove2.me/theorems/6db29534-7298-5821-ba9c-ba0c222826b7
-- title:
--   Global Theory: exists is Lie Basis eigen
-- statement:
--   The Global Theory construction uses the exists is Lie Basis eigen property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/UnitaryExistence/ExistsIsLieBasisEigen.lean#L248-L295
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/UnitaryExistence/ExistsIsLieBasisEigen.lean#L248-L295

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
open GlobalTheory
open LieEigen

theorem GlobalTheory.exists_isLieBasis_eigen : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Host E) (D : Datum H) (l : Level H) (c : Coeff l) (g : ℕ) (ty : Fin g → (E →+* ℂ)), IsTypeFn H D.p D.q ty → ∀ (R : Type) [CommRing R] (j : c.F →+* R) (o : Obj D l (baseKA l) (spMap j ≫ spMap (IntermediateField.inclusion c.le).toRingHom)) (n : ℕ) (v₀ : Fin n → (epsR R ⟶ o.t.G)), IsLieBasis v₀ → ∀ p : PrimeSpectrum R, ∃ r ∉ p.asIdeal, ∀ (t' : SAB H (Sp (Localization.Away r))), Nonempty (SABMap t' o.t (spMap (algebraMap R (Localization.Away r)))) → ∃ v : Fin g → (epsR (Localization.Away r) ⟶ t'.G), (IsLieBasis v ∧ ∀ i a, (v i ≫ t'.act.act a).left = spMap (epsScaleR (algebraMap R (Localization.Away r) (j ⟨ty i (a : E), c.conj (ty i) a⟩))) ≫ (v i).left) := by sorry
