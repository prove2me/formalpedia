-- Prove2me | Theorems.hex_7d.hex_c2.Thm_GlobalTheory_CompactHarm_col_degree
-- name    : GlobalTheory.CompactHarm.col_degree
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T03:35:28.308454+00:00
-- url     : https://prove2.me/theorems/7dc272f6-3144-5eed-9325-9b3d48c1bdf1
-- title:
--   Compact Harm: col degree
-- statement:
--   The Compact Harm construction uses the col degree property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsUniqueJointTop.lean#L26-L33
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsUniqueJointTop.lean#L26-L33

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

theorem GlobalTheory.CompactHarm.col_degree (z : Fin k × Fin m → σ) (y : Fin l × Fin m → σ) {P : MvPolynomial σ ℂ}
    {i : Fin m} {w : ℂ} (h : mixedOp ℂ z y i i P = w • P) {s : σ →₀ ℕ} (hs : s ∈ P.support) :
    ((∑ c, (s (z (c, i)) : ℤ) - ∑ d, (s (y (d, i)) : ℤ) : ℤ) : ℂ) = w := by sorry
