-- Prove2me | Theorems.hex_a0.hex_43.Thm_GlobalTheory_ThetaTranslateLocal_iso_comp
-- name    : GlobalTheory.ThetaTranslateLocal.iso_comp
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T13:38:04.458395+00:00
-- url     : https://prove2.me/theorems/a043ccff-3f25-5898-8f4f-41e208e2430b
-- title:
--   Theta Translate Local: iso comp
-- statement:
--   The Theta Translate Local construction uses the iso comp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LocalFactorTrivializationExists.lean#L23-L33
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LocalFactorTrivializationExists.lean#L23-L33

import Mathlib
import Definitions.hex_43.hex_d6.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_SiegelReframe
import Definitions.hex_4c.hex_76.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FactorOfAutomorphyLogarithmStatement
import Definitions.hex_86.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaQuasiPeriodicNormalFormStatement
import Definitions.hex_54.hex_62.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdditivePeriodExponentLinearStatement
import Definitions.hex_8c.hex_28.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalFactorTrivializationExists
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe
open scoped Real ContDiff
noncomputable section
open GlobalTheory GlobalTheory.ThetaTranslateLocal
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {g : ℕ}

theorem GlobalTheory.ThetaTranslateLocal.iso_comp {U : Set E} {τ : E → Matrix (Fin g) (Fin g) ℂ} {M : Submodule ℤ (Fl g)}
    {j j' j'' : Fl g → Pt E g → ℂ} {φ φ' : Pt E g → ℂ}
    (h : IsBundleIso U τ M j j' φ) (h' : IsBundleIso U τ M j' j'' φ') :
    IsBundleIso U τ M j j'' (fun P => φ P * φ' P) := by sorry
