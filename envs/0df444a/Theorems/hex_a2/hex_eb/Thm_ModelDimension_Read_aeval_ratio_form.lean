-- Prove2me | Theorems.hex_a2.hex_eb.Thm_ModelDimension_Read_aeval_ratio_form
-- name    : ModelDimension.Read.aeval_ratio_form
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T05:04:01.26169+00:00
-- url     : https://prove2.me/theorems/a2eb6460-42ed-5fac-bfe3-8ed3b99136c9
-- title:
--   Read: aeval ratio form
-- statement:
--   The Read construction uses the aeval ratio form property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/CommonZeroEvaluation/AevalRatioForm.lean#L26-L31
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/CommonZeroEvaluation/AevalRatioForm.lean#L26-L31

import Mathlib
import Definitions.hex_06.hex_2a.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_FormOffSpecializationRing
import Definitions.hex_49.hex_44.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_RootOriginGenericFrameBound
import Definitions.hex_f5.hex_7b.Def_Development_WeilBound_CoreStatements_CommonZeroEvaluation_AevalRatioForm
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain
open Formalism.L2.Pj ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo
open GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Rec
noncomputable section
open ModelDimension ModelDimension.Read
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)] {Ω : Type} [Field Ω]

theorem ModelDimension.Read.aeval_ratio_form (y : (Σ k, ι k) → Ω) (cc : ∀ k, ι k) {f : MRing ι} {d : K → ℕ} (hf : IsMultiHomog f d) :
    MvPolynomial.aeval (fun q : Σ k, ι k => y q / y ⟨q.1, cc q.1⟩) f =
      (∏ k, (y ⟨k, cc k⟩)⁻¹ ^ d k) * MvPolynomial.aeval y f := by sorry
