-- Prove2me | Theorems.hex_a6.hex_5c.Thm_GlobalTheory_CompactHarm_mixedWeight_restrict
-- name    : GlobalTheory.CompactHarm.mixedWeight_restrict
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T03:42:39.017273+00:00
-- url     : https://prove2.me/theorems/a65ca21d-29cf-4585-b26b-6dd2f590e8e5
-- title:
--   Compact Harm: mixed Weight restrict
-- statement:
--   The Compact Harm construction uses the mixed Weight restrict property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsUniqueJointTop.lean#L198-L214
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsUniqueJointTop.lean#L198-L214

import Mathlib
import Definitions.hex_26.hex_99.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_RowHighestLeSpanColWordComplex
import Definitions.hex_f9.hex_73.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUniqueJointTop
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial GlobalTheory.Capelli GlobalTheory.Harm GlobalTheory.Harm.HighestUnique
open GlobalTheory GlobalTheory.CompactHarm
variable {σ τ : Type} {k l m p q : ℕ}

theorem GlobalTheory.CompactHarm.mixedWeight_restrict (hp : p ≤ k) (hq : q ≤ l) (a : Fin k → ℕ) (b : Fin l → ℕ)
    (ha0 : ∀ c : Fin k, p ≤ c → a c = 0) (hb0 : ∀ d : Fin l, q ≤ d → b d = 0) :
    mixedWeight m (fun c => a (Fin.castLE hp c)) (fun d => b (Fin.castLE hq d)) =
      mixedWeight m a b := by sorry
