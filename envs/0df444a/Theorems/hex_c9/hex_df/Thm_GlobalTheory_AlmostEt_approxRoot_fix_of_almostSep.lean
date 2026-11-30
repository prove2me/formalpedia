-- Prove2me | Theorems.hex_c9.hex_df.Thm_GlobalTheory_AlmostEt_approxRoot_fix_of_almostSep
-- name    : GlobalTheory.AlmostEt.approxRoot_fix_of_almostSep
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T16:50:33.305964+00:00
-- url     : https://prove2.me/theorems/c9dfc9b9-6f7c-59e4-9ae6-18547527942a
-- title:
--   Almost Et: approx Root fix of almost Sep
-- statement:
--   The Almost Et construction uses the approx Root fix of almost Sep property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ApproxPthRootFixedSubfieldOfAlmostEtale.lean#L11-L60
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ApproxPthRootFixedSubfieldOfAlmostEtale.lean#L11-L60

import Mathlib
import Definitions.hex_22.hex_8e.Def_Development_AbelianVarietyTheory_Definitions_Foundations_CosetTrace
import Definitions.hex_f0.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsPthPowerScaleThinShellStatement
import Definitions.hex_5f.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_PowMulApproxPowOfAlmostEtaleSeparatingFamilyStatement
import Definitions.hex_b7.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ApproxPthRootFixedSubfieldOfAlmostEtale
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.AlmostEt
open scoped NNReal
open GlobalTheory GlobalTheory.AlmostEt

theorem GlobalTheory.AlmostEt.approxRoot_fix_of_almostSep : ∀ (L : Type) [Field L] (v : Valuation L ℝ≥0) (p : ℕ),
    p.Prime → 0 < v (p : L) → v (p : L) < 1 → ∀ (G : Type) [Group G] [MulSemiringAction G L],
    (∀ (g : G) (x : L), v (g • x) = v x) → ∀ N : Subgroup G, N.FiniteIndex → AlmostSep v N →
    ApproxRoot p v (Fix L (⊤ : Subgroup G)) → ApproxRoot p v (Fix L N) := by sorry
