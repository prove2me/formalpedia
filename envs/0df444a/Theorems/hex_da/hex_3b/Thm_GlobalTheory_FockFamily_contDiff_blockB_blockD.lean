-- Prove2me | Theorems.hex_da.hex_3b.Thm_GlobalTheory_FockFamily_contDiff_blockB_blockD
-- name    : GlobalTheory.FockFamily.contDiff_blockB_blockD
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T02:06:29.385615+00:00
-- url     : https://prove2.me/theorems/da3b6839-f7f8-5cc3-b6cc-b4a909f016d5
-- title:
--   Fock Family: cont Diff block B block D
-- statement:
--   The Fock Family construction uses the cont Diff block B block D property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ContDiffProdLinearMapUpperRightLowerRightBlocks.lean#L8-L18
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ContDiffProdLinearMapUpperRightLowerRightBlocks.lean#L8-L18

import Mathlib
import Definitions.hex_0f.hex_84.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_PairInfApply
import Definitions.hex_a5.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FockFormApply
import Definitions.hex_f8.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ContDiffProdLinearMapUpperRightLowerRightBlocks
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory
open GlobalTheory GlobalTheory.FockFamily

theorem GlobalTheory.FockFamily.contDiff_blockB_blockD {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    (J : ℝ → (V × V) →ₗ[ℝ] (V × V)) (hJ : ∀ w, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) fun t => J t w) :
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun t => GlobalTheory.FockFamily.blockB (J t)) ∧
      ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun t => GlobalTheory.FockFamily.blockD (J t)) := by sorry
