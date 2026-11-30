-- Prove2me | Theorems.hex_76.hex_c9.Thm_GlobalTheory_CompanionTheory_OntoDLog_form_cons_mem
-- name    : GlobalTheory.CompanionTheory.OntoDLog.form_cons_mem
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T18:44:44.235921+00:00
-- url     : https://prove2.me/theorems/76c9792a-0f94-5b2a-9f0c-b7f156e6c8cf
-- title:
--   Onto DLog: form cons mem
-- statement:
--   The Onto DLog construction uses the form cons mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/FormConsEqSmul.lean#L15-L18
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/FormConsEqSmul.lean#L15-L18

import Mathlib
import Definitions.hex_e8.hex_c0.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_HodgeSurjectivity_FormLaws
import Definitions.hex_a5.hex_f6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FormConsEqSmul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CrystallineSemistableComparison.Onto
set_option autoImplicit false
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.OntoDLog
variable {K A : Type} [CommRing K] [CommRing A] [Algebra K A]

theorem GlobalTheory.CompanionTheory.OntoDLog.form_cons_mem {a : ℕ} (f h : A) (g : Fin a → A) :
    form K h (Fin.cons f g : Fin (a + 1) → A) ∈ relOm K (Ideal.span {f}) (a + 1) := by sorry
