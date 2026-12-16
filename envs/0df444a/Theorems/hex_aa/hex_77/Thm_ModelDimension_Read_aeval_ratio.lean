-- Prove2me | Theorems.hex_aa.hex_77.Thm_ModelDimension_Read_aeval_ratio
-- name    : ModelDimension.Read.aeval_ratio
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T21:34:54.042196+00:00
-- url     : https://prove2.me/theorems/aa77a047-e4f1-5a46-83fe-5d66b7d4f000
-- title:
--   Read: aeval ratio
-- statement:
--   The Read construction uses the aeval ratio property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/CommonZeroEvaluation/AevalRatioForm.lean#L16-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/CommonZeroEvaluation/AevalRatioForm.lean#L16-L24

import Mathlib
import Definitions.hex_06.hex_2a.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_FormOffSpecializationRing
import Definitions.hex_49.hex_44.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_RootOriginGenericFrameBound
import Definitions.hex_f5.hex_7b.Def_Development_WeilBound_CoreStatements_CommonZeroEvaluation_AevalRatioForm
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

theorem ModelDimension.Read.aeval_ratio (y : (Σ k, ι k) → Ω) (cc : ∀ k, ι k) (f : MRing ι) :
    MvPolynomial.aeval (fun q : Σ k, ι k => y q / y ⟨q.1, cc q.1⟩) f =
      MvPolynomial.eval (fun k => (y ⟨k, cc k⟩)⁻¹) (mConeMap y f) := by sorry
