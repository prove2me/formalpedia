-- Prove2me | Theorems.hex_6a.hex_de.Thm_GlobalTheory_UseLoc_DescHf_exists_retraction
-- name    : GlobalTheory.UseLoc.DescHf.exists_retraction
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-07T02:49:22.598881+00:00
-- url     : https://prove2.me/theorems/6aded717-80ad-58e6-b699-5d9176596648
-- title:
--   Desc Hf: exists retraction
-- statement:
--   The Desc Hf construction uses the exists retraction property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/MemFinitePartOfLift.lean#L14-L29
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/MemFinitePartOfLift.lean#L14-L29

import Mathlib
import Definitions.hex_ab.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LiftQMk
import Definitions.hex_9c.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CrystallineCocycleTransportConjugation
import Definitions.hex_7d.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_LocalCoefficientChangeCompare
import Definitions.hex_c9.hex_6d.Def_Formalism_LocalRingCardinality_SpanPowerMembership_NDLocE
import Definitions.hex_5c.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsIntegralRetractionLocalIntegersStatement
import Definitions.hex_bc.hex_77.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsFieldExtensionOfIntegralRetractionStatement
import Definitions.hex_61.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MemFinitePartOfLift
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions Formalism.MainNotions.N Formalism.WeaklyAdmissibleFiltrations GlobalTheory.Pass GlobalTheory.Cut GlobalTheory.UseLoc Module
open GlobalTheory GlobalTheory.UseLoc GlobalTheory.UseLoc.DescHf

theorem GlobalTheory.UseLoc.DescHf.exists_retraction {l : ℕ} [Fact l.Prime] {LL LL' : FinExt l} (h : LL.1 ≤ LL'.1) :
    ∃ p : ↥LL'.1 →ₗ[ℚ_[l]] ↥LL.1, (∀ (a : ↥LL.1) (x : ↥LL'.1), p (IntermediateField.inclusion h a * x) = a * p x) ∧
      (∀ a : ↥LL.1, p (IntermediateField.inclusion h a) = a) ∧ (∀ x : ↥LL'.1, x ∈ OL LL' → p x ∈ OL LL) := by sorry
