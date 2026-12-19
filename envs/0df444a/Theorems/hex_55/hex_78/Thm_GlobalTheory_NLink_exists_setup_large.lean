-- Prove2me | Theorems.hex_55.hex_78.Thm_GlobalTheory_NLink_exists_setup_large
-- name    : GlobalTheory.NLink.exists_setup_large
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-07T02:40:09.605074+00:00
-- url     : https://prove2.me/theorems/55781c50-dbb0-5d76-83db-ad52001d4c6b
-- title:
--   NLink: exists setup large
-- statement:
--   The NLink construction uses the exists setup large property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsHubDataFamily.lean#L23-L50
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsHubDataFamily.lean#L23-L50

import Mathlib
import Definitions.hex_ca.hex_39.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_BoundAtTwoAndThreeForFamily
import Definitions.hex_59.hex_40.Def_Formalism_SharpRestriction_GlobalTheoremInputs
import Definitions.hex_e5.hex_a3.Def_Formalism_SharpRestriction_LevelLetterCocycles_JointConditionsZpowers_JointConditionTameBound
import Definitions.hex_80.hex_ca.Def_Formalism_SharpRestriction_LevelLetterCocycles_JointConditionsZpowers_CrysOnCond
import Definitions.hex_f1.hex_81.Def_Formalism_SharpRestriction_LevelLetterCocycles_WachCoordinates
import Definitions.hex_1c.hex_49.Def_Formalism_SharpRestriction_LevelLetterCocycles_RamifiedCoefficientChains
import Definitions.hex_f6.hex_33.Def_Formalism_SharpRestriction_LevelLetterCocycles_ArcLiftingSetup
import Definitions.hex_44.hex_aa.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_BaseSizes
import Definitions.hex_0a.hex_90.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AdmissibleParametersOfLargeScale
import Definitions.hex_9c.hex_da.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ChebotarevDegreeOne
import Definitions.hex_3c.hex_36.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsHubData
import Definitions.hex_66.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_PsiAtPsiAt
import Definitions.hex_db.hex_75.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LocalGlobalAssembly
import Definitions.hex_9d.hex_91.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ResidualAbsIrredGoodPointOfResidualIrred
import Definitions.hex_dc.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ChosenTwistAnnihilatesSelmerGroupsStatement
import Definitions.hex_47.hex_94.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsWachFunctorComparisonOfBhattScholzeStatement
import Definitions.hex_1c.hex_df.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SpecialPrimesSmallAlongFamilyStatement
import Definitions.hex_39.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsHubDataFamily
import Theorems.hex_69.hex_73.Thm_GlobalTheory_CuspRep_CG_IsLoc_loc
import Theorems.hex_26.hex_4d.Thm_GlobalTheory_NRows_LamUsed_loc

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions Formalism.MainNotions.N Formalism.WeaklyAdmissibleFiltrations GlobalTheory.NLink
open GlobalTheory GlobalTheory.NLink

theorem GlobalTheory.NLink.exists_setup_large : Hypotheses₂ → ∀ {eps : ℝ} (Fm : FamP eps), ∀ (C C₂ : ℝ) (CT : ℕ), TwGood Fm → FactsF Fm C CT → ∃ x0 : ℝ, ∀ x ≥ x0, ∀ (hx : Fm.x1 < x) (i : Fm.Ix x), TwistedPlaces.ShaFinOdd (Fm.D x i) → ∀ exc : Finset ℕ, ∃ (HW : HWOf (Fm.D x i).loc) (F : FonOf (Fm.D x i).loc (Fm.D x i).locA HW) (_ : CmpOf (Fm.D x i).loc (Fm.D x i).locA HW F) (X : KillingConditions.HubData (Fm.D x i)), X.exc = exc ∧ AdmissibleParameterJ.AdmJ (Fm.L x i) ∧ Setup (Fm.L x i) (Fm.ex x hx i).nch HW X C₂ := by sorry
