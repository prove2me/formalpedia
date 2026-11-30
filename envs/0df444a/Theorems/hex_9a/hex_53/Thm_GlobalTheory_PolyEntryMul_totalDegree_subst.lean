-- Prove2me | Theorems.hex_9a.hex_53.Thm_GlobalTheory_PolyEntryMul_totalDegree_subst
-- name    : GlobalTheory.PolyEntryMul.totalDegree_subst
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T10:54:12.35726+00:00
-- url     : https://prove2.me/theorems/9a5327df-ef50-48a6-bee1-b050e1fbcad0
-- title:
--   Poly Entry Mul: total Degree subst
-- statement:
--   The Poly Entry Mul construction uses the total Degree subst property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsPolyEntriesConjLeftRightMul.lean#L29-L34
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsPolyEntriesConjLeftRightMul.lean#L29-L34

import Mathlib
import Definitions.hex_76.hex_32.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPolyEntriesConjLeftRightMul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial
open GlobalTheory GlobalTheory.PolyEntryMul

theorem GlobalTheory.PolyEntryMul.totalDegree_subst {n : ℕ} (a b : Matrix (Fin n) (Fin n) ℂ) (i) :
    (subst a b i).totalDegree ≤ 1 := by sorry
