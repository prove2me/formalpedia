-- Prove2me | Theorems.hex_aa.hex_c3.Thm_GlobalTheory_DZero_PsiM_ord_eq_one
-- name    : GlobalTheory.DZero.PsiM.ord_eq_one
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T01:46:11.88893+00:00
-- url     : https://prove2.me/theorems/aac3b173-09a6-5009-9d0f-b2b1266db5cd
-- title:
--   Psi M: ord eq one
-- statement:
--   The Psi M construction uses the ord eq one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsAddCharConductorMaxIdeal.lean#L30-L31
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsAddCharConductorMaxIdeal.lean#L30-L31

import Mathlib
import Definitions.hex_f4.hex_0d.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_FinCuspOne
import Definitions.hex_ee.hex_74.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_TeichmullerInertiaLabelCondition
import Definitions.hex_17.hex_97.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_PadicIsNonarchimedeanLocalField
import Definitions.hex_c6.hex_68.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsAddCharConductorMaxIdeal
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_ee.hex_f2.Thm_GlobalTheory_SmGL_ord_eq_one

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain ValuativeRel Matrix Polynomial MeasureTheory Formalism.ConjugateSelfDual ReciprocityTheory.Gal GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.LocGL GlobalTheory.Whittaker GlobalTheory.WeilDeligne GlobalTheory.LocLanglands GlobalTheory.DZero
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
noncomputable section
open GlobalTheory GlobalTheory.DZero GlobalTheory.DZero.PsiM
variable (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
variable {k}

theorem GlobalTheory.DZero.PsiM.ord_eq_one {ϖ : kˣ} (hϖ : valuation k (ϖ : k) = uniformizer k) : ord k ϖ = 1 := by sorry
