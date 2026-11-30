-- Prove2me | Theorems.hex_62.hex_c9.Thm_GlobalTheory_PrinTwo_dilF_eq_of_close
-- name    : GlobalTheory.PrinTwo.dilF_eq_of_close
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T10:55:28.439348+00:00
-- url     : https://prove2.me/theorems/62c9d300-197b-412d-a558-4ad55737078a
-- title:
--   Prin Two: dil F eq of close
-- statement:
--   The Prin Two construction uses the dil F eq of close property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TranslationDilationStableRadialElement.lean#L14-L33
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TranslationDilationStableRadialElement.lean#L14-L33

import Mathlib
import Definitions.hex_76.hex_41.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WEMulNUMulTD
import Definitions.hex_84.hex_57.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TranslationDilationStableRadialElement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open ValuativeRel
open GlobalTheory GlobalTheory.PrinTwo
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]

theorem GlobalTheory.PrinTwo.dilF_eq_of_close {Φ : k → ℂ} (r R : kˣ)
    (hLC : ∀ x y : k, valuation k y ≤ valuation k (r : k) → Φ (x + y) = Φ x)
    (hCS : ∀ x : k, valuation k (R : k) < valuation k x → Φ x = 0) {z w : k}
    (hz : valuation k z = 1) (hw : valuation k w = 1)
    (hzw : valuation k (w - z) ≤ valuation k (r : k) * (valuation k (R : k))⁻¹) :
    dilF Φ w = dilF Φ z := by sorry
