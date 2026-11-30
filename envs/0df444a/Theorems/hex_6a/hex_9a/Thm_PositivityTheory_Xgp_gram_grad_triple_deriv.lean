-- Prove2me | Theorems.hex_6a.hex_9a.Thm_PositivityTheory_Xgp_gram_grad_triple_deriv
-- name    : PositivityTheory.Xgp.gram_grad.triple_deriv
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T09:07:31.096632+00:00
-- url     : https://prove2.me/theorems/6a9a2de2-20d3-428e-bcb9-f87a124b9be9
-- title:
--   gram grad: triple deriv
-- statement:
--   The gram grad construction uses the triple deriv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PluriharmonicCharts/TripleDeriv.lean#L6-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PluriharmonicCharts/TripleDeriv.lean#L6-L22

import Mathlib
import Definitions.hex_02.hex_69.Def_Development_WeilBound_CoreStatements_PluriharmonicCharts_TripleDeriv
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix
open PositivityTheory PositivityTheory.Xgp PositivityTheory.Xgp.gram_grad

theorem PositivityTheory.Xgp.gram_grad.triple_deriv {n k : ℕ} (G : ℝ → Matrix (Fin n) (Fin n) ℂ) (V : ℝ → Matrix (Fin n) (Fin k) ℂ)
    (G' : Matrix (Fin n) (Fin n) ℂ) (V' : Matrix (Fin n) (Fin k) ℂ) (t : ℝ)
    (hG : ∀ p q, HasDerivAt (fun s => G s p q) (G' p q) t)
    (hV : ∀ p q, HasDerivAt (fun s => V s p q) (V' p q) t) (p q : Fin k) :
    HasDerivAt (fun s => ((V s)ᴴ * G s * V s) p q)
      ((V'ᴴ * G t * V t + (V t)ᴴ * G' * V t + (V t)ᴴ * G t * V') p q) t := by sorry
