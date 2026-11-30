-- Prove2me | Theorems.hex_70.hex_a1.Thm_GlobalTheory_CompactHarm_colOp_homog
-- name    : GlobalTheory.CompactHarm.colOp_homog
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T03:35:27.290481+00:00
-- url     : https://prove2.me/theorems/70a127c8-93bb-5653-b4dd-0dc2466b6967
-- title:
--   Compact Harm: col Op homog
-- statement:
--   The Compact Harm construction uses the col Op homog property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsUniqueJointTop.lean#L63-L67
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsUniqueJointTop.lean#L63-L67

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

theorem GlobalTheory.CompactHarm.colOp_homog {I J : Type} [Fintype I] (z : I × J → σ) (i j : J) {d : ℕ}
    {P : MvPolynomial σ ℂ} (h : P ∈ homogeneousSubmodule σ ℂ d) :
    colOp ℂ z i j P ∈ homogeneousSubmodule σ ℂ d := by sorry
