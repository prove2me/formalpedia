-- Prove2me | Theorems.hex_73.hex_92.Thm_GlobalTheory_LKMid_eval_eq_zero_of_eigenvector
-- name    : GlobalTheory.LKMid.eval_eq_zero_of_eigenvector
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T18:47:09.718142+00:00
-- url     : https://prove2.me/theorems/73923e5b-90b5-56fd-a2fa-a9b6304e13a4
-- title:
--   LKMid: eval eq zero of eigenvector
-- statement:
--   The LKMid construction uses the eval eq zero of eigenvector property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MarkedRootRealSignatureOne.lean#L8-L16
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MarkedRootRealSignatureOne.lean#L8-L16

import Mathlib
import Definitions.hex_f3.hex_5c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsRootSelectionUnitaryRankOne
import Definitions.hex_52.hex_de.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MarkedRootRealSignatureOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix NumberField GlobalTheory.LKTrip GlobalTheory.LKRes GlobalTheory.LKMid GlobalTheory.LKCount
open scoped TensorProduct Classical
open GlobalTheory GlobalTheory.LKMid

theorem GlobalTheory.LKMid.eval_eq_zero_of_eigenvector {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ) (x : Fin n → ℂ) (μ : ℂ) (hx : x ≠ 0)
    (hM : M *ᵥ x = μ • x) (q : Polynomial ℂ) (hq : Polynomial.aeval M q = 0) : q.eval μ = 0 := by sorry
