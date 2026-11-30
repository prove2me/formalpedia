-- Prove2me | Theorems.hex_7a.hex_c8.Thm_GlobalTheory_TranslNatural_fderiv_comp_transl
-- name    : GlobalTheory.TranslNatural.fderiv_comp_transl
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T10:58:54.846116+00:00
-- url     : https://prove2.me/theorems/7ac82297-1897-48e3-901e-4fb0116db77e
-- title:
--   Transl Natural: fderiv comp transl
-- statement:
--   The Transl Natural construction uses the fderiv comp transl property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SuperconnCompPeriodTranslation.lean#L48-L69
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SuperconnCompPeriodTranslation.lean#L48-L69

import Mathlib
import Definitions.hex_3c.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HolomorphicConnectionAddSection
import Definitions.hex_45.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TranslationPreservesFlatForm
import Definitions.hex_24.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SuperconnCompPeriodTranslation
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Set Filter Topology GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe GlobalTheory.TorsionForm
open scoped Real ContDiff
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.TranslNatural
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {g : ℕ}

theorem GlobalTheory.TranslNatural.fderiv_comp_transl {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
    {B : Set E} {τ : E → Matrix (Fin g) (Fin g) ℂ}
    (hτ : IsPeriodMap B τ) (x : Fl g) {P : Pt E g} (hP : P.1 ∈ B) (f : Pt E g → W) :
    fderiv ℝ (fun Q => f (transl τ x Q)) P =
      (fderiv ℝ f (transl τ x P)).comp (fderiv ℝ (transl τ x) P) := by sorry
