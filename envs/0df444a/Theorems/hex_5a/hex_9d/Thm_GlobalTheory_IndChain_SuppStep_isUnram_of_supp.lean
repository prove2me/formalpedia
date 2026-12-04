-- Prove2me | Theorems.hex_5a.hex_9d.Thm_GlobalTheory_IndChain_SuppStep_isUnram_of_supp
-- name    : GlobalTheory.IndChain.SuppStep.isUnram_of_supp
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T03:10:25.130057+00:00
-- url     : https://prove2.me/theorems/5a9d3bbe-99d3-5cb6-ad3f-0871f3586c15
-- title:
--   Supp Step: is Unram of supp
-- statement:
--   The Supp Step construction uses the is Unram of supp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExtTensorTwistApply.lean#L20-L30
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExtTensorTwistApply.lean#L20-L30

import Mathlib
import Definitions.hex_73.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsComp
import Definitions.hex_f2.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_HasSupportOfIsSubquotientProdIrr
import Definitions.hex_87.hex_b5.Def_Formalism_LocalToGlobal_NormalizedHeckeFactors_TypesDefs
import Definitions.hex_c0.hex_5e.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_HasFiniteLengthOfIsIrreducible
import Definitions.hex_d3.hex_63.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_ExistsCellOfIsSubquotient
import Definitions.hex_17.hex_97.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_PadicIsNonarchimedeanLocalField
import Definitions.hex_f9.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExtTensorTwistApply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal ReciprocityTheory.Aut Formalism.AUTREP Formalism.L2 Formalism.L2.NT NumberField IsDedekindDomain Polynomial GlobalTheory.TypeRec GlobalTheory.GLq GlobalTheory.GLp GlobalTheory.SerSys
attribute [local instance] GlobalTheory.TypeRec.factG
noncomputable section
open GlobalTheory GlobalTheory.IndChain GlobalTheory.IndChain.SuppStep
open GlobalTheory.SmGL GlobalTheory.PRep GlobalTheory.LocGL
open scoped TensorProduct
variable {g : ℕ} [Fact g.Prime]

theorem GlobalTheory.IndChain.SuppStep.isUnram_of_supp {ν : ℚ_[g]ˣ →* ℂˣ} (h : Supp.IsUnram ν) : GlobalTheory.SplitWeil.IsUnram ν := by sorry
