-- Prove2me | Theorems.hex_9d.hex_32.Thm_GlobalTheory_UnrCycExt_isPlaceOver_placeBelow
-- name    : GlobalTheory.UnrCycExt.isPlaceOver_placeBelow
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T23:24:45.60386+00:00
-- url     : https://prove2.me/theorems/9d3229f8-3b84-59cf-a4cd-df0aa7455a07
-- title:
--   Unr Cyc Ext: is Place Over place Below
-- statement:
--   The Unr Cyc Ext construction uses the is Place Over place Below property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExtensionUnramifiedAtOnePlace.lean#L65-L67
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExtensionUnramifiedAtOnePlace.lean#L65-L67

import Mathlib
import Definitions.hex_cf.hex_02.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__DepthZeroTypeInertia_4c9c4d72e43f0fb4
import Definitions.hex_fd.hex_0e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsUniqueHcharOfFiniteOrder_ea3c3b0616a9bf04
import Definitions.hex_5e.hex_60.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_PadicRingEquivAdicCompletionPlaceUnramifiedDegreStatement
import Definitions.hex_20.hex_37.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_EqOfRootCongrOfDerivUnitStatement
import Definitions.hex_1c.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FrobeniusPowApplySubPowLtOneStatement
import Definitions.hex_21.hex_54.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NotMemSqOfDerivativeStatement
import Definitions.hex_16.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CardQuotientEqOfPowSubSelfMemStatement
import Definitions.hex_ed.hex_97.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsTotallyComplexOfPrimitiveRootThreeLeStatement
import Definitions.hex_e5.hex_93.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TotallyComplexOfRootQuadraticNegDiscStatement
import Definitions.hex_56.hex_83.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExtensionUnramifiedAtOnePlace
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Polynomial Neutral.B1 ReciprocityTheory.Neutral.Bridge.HCFR Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.L2.Host GlobalTheory.HeckeGal GlobalTheory.WeilDeligne GlobalTheory.LocGL GlobalTheory.LocLanglands GlobalTheory.GLq GlobalTheory.SmGL Formalism.L2.NT
noncomputable section
open GlobalTheory GlobalTheory.UnrCycExt
variable {Ω : Type} [Field Ω]

theorem GlobalTheory.UnrCycExt.isPlaceOver_placeBelow (K : Type) [Field K] [NumberField K] [Algebra K Ω] (A : ValuationSubring Ω)
    (x₀ : 𝓞 K) (h0 : x₀ ≠ 0) (hv : A.valuation (algebraMap K Ω (x₀ : K)) < 1) :
    IsPlaceOver A (placeBelow K A x₀ h0 hv) := by sorry
