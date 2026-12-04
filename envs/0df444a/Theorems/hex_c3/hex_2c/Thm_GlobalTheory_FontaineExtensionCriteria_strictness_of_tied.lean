-- Prove2me | Theorems.hex_c3.hex_2c.Thm_GlobalTheory_FontaineExtensionCriteria_strictness_of_tied
-- name    : GlobalTheory.FontaineExtensionCriteria.strictness_of_tied
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T02:00:22.753318+00:00
-- url     : https://prove2.me/theorems/c32cca86-d9e8-57d6-b94e-7c70565be524
-- title:
--   Fontaine Extension Criteria: strictness of tied
-- statement:
--   The Fontaine Extension Criteria construction uses the strictness of tied property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/StrictnessOfTied.lean#L31-L33
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/StrictnessOfTied.lean#L31-L33

import Mathlib
import Definitions.hex_2c.hex_eb.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_JSmul
import Definitions.hex_9f.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsCrystallineIffMemH1f
import Definitions.hex_ea.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FilteredIsoOfFilZero
import Definitions.hex_26.hex_93.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsAdaptedOfSurjective
import Definitions.hex_1b.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FontaineInequalityDcrisFiniteConcreteRings
import Definitions.hex_43.hex_15.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsDeRhamOfIsCrystallineSpan
import Definitions.hex_36.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_StrictnessOfTied
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.AdmLoc GlobalTheory.TopSteps Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions
open GlobalTheory GlobalTheory.FontaineExtensionCriteria

theorem GlobalTheory.FontaineExtensionCriteria.strictness_of_tied {l : ℕ} [Fact l.Prime] {P : LocPrime l} {AI : LocAinf l P} (T : LocTied l P AI) :
    GlobalTheory.IndefiniteRowSideFullHecke.JumpMultiplicityDual.Strictness l P := by sorry
