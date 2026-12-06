-- Prove2me | Theorems.hex_d0.hex_19.Thm_GlobalTheory_NLink_admittedStatements_of_localBoundsConclusion
-- name    : GlobalTheory.NLink.admittedStatements_of_localBoundsConclusion
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T04:34:29.158323+00:00
-- url     : https://prove2.me/theorems/d0197f08-2b2b-589e-9756-393f26159cce
-- title:
--   NLink: admitted Statements of local Bounds Conclusion
-- statement:
--   The NLink construction uses the admitted Statements of local Bounds Conclusion property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/AdmittedStatementsOfLocalBoundsConclusion.lean#L15-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/AdmittedStatementsOfLocalBoundsConclusion.lean#L15-L26

import Mathlib
import Definitions.hex_a0.hex_c0.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_BoundAtTwoThreeFamily
import Definitions.hex_59.hex_40.Def_Formalism_SharpRestriction_GlobalTheoremInputs
import Definitions.hex_39.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AdmissibleTableOfLocalBoundsStatement
import Definitions.hex_bc.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LocalBoundTableAllPrimesSizeConditionFiveStatement
import Definitions.hex_ae.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LocalBoundTableAllPrimesSizeConditionSixStatement
import Definitions.hex_35.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LocalBoundTableAllPrimesVanishingExcludedStatement
import Definitions.hex_c6.hex_05.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LocalBoundTableAllPrimesConditionTwoThreeStatement
import Definitions.hex_6f.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LocalBoundTableAllPrimesRamifiedTypePrimesStatement
import Definitions.hex_5f.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LocalBoundTableAllPrimesRowsAndBandStatement
import Definitions.hex_71.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AdmittedStatementsOfLocalBoundsConclusion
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

theorem GlobalTheory.NLink.admittedStatements_of_localBoundsConclusion : ∀ (D : D7) (L : SizeData₂ D) (P : ParameterChoice' D L) (X : KillingConditions.HubData D) (C : ℝ),
    Concl L P X C → ∃ tb : TwistedPlaces.Tab L, TwistedPlaces.AdmT L tb C P := by sorry
