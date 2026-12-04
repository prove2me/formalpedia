-- Prove2me | Theorems.hex_68.hex_af.Thm_GlobalTheory_BranchFormula_coefLast_blockAct
-- name    : GlobalTheory.BranchFormula.coefLast_blockAct
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T10:23:54.989476+00:00
-- url     : https://prove2.me/theorems/68afd92b-f4a6-5512-9c55-2fd9afe3e9cc
-- title:
--   Branch Formula: coef Last block Act
-- statement:
--   The Branch Formula construction uses the coef Last block Act property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/SplitLastBlockActX.lean#L241-L257
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/SplitLastBlockActX.lean#L241-L257

import Mathlib
import Definitions.hex_29.hex_90.Def_Formalism_LocalToGlobal_Columns_FiniteSumNonzeroLargeDepth
import Definitions.hex_b8.hex_35.Def_Formalism_LocalToGlobal_Columns_CoefColLemmas
import Definitions.hex_a8.hex_ba.Def_Formalism_SharpRestriction_Divisibility_PrimeDegreeVariant
import Definitions.hex_b4.hex_65.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_SplitLastBlockActX
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial
noncomputable section
open GlobalTheory GlobalTheory.BranchFormula
open Formalism.BasicNotions Formalism.L2.DIV Formalism.L2.Col Formalism.L2.Col.Br
variable (K : Type) [Field K] (ι : Type) {N n : ℕ} (hN : N = n + 1)

theorem GlobalTheory.BranchFormula.coefLast_blockAct [Fintype ι] (b : ι → Fin n → ℕ) (A' : ι → Matrix (Fin N) (Fin N) K)
    (A : ι → Matrix (Fin n) (Fin n) K) (t : ι → K) (h : ∀ τ, IsBlock hN (A' τ) (A τ) (t τ)) (F : Pol K ι N) :
    coefLast hN b (Formalism.GradedWeylDivisibility.blockAct K A' F) =
      (∏ τ, t τ ^ ∑ s, b τ s) • Formalism.GradedWeylDivisibility.blockAct K A (coefLast hN b F) := by sorry
