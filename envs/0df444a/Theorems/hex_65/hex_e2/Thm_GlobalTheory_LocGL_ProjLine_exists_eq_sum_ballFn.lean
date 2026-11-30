-- Prove2me | Theorems.hex_65.hex_e2.Thm_GlobalTheory_LocGL_ProjLine_exists_eq_sum_ballFn
-- name    : GlobalTheory.LocGL.ProjLine.exists_eq_sum_ballFn
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T05:33:32.643252+00:00
-- url     : https://prove2.me/theorems/65e2bcb8-bdb4-59e8-a83f-2b985cde4ff3
-- title:
--   Proj Line: exists eq sum ball Fn
-- statement:
--   The Proj Line construction uses the exists eq sum ball Fn property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsEqSumBallFn.lean#L67-L109
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsEqSumBallFn.lean#L67-L109

import Mathlib
import Definitions.hex_76.hex_19.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_NonemptyEquivMultiProdOne
import Definitions.hex_33.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_InductionContragredient
import Definitions.hex_0a.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsEqSumBallFn
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open ValuativeRel OnePoint
open GlobalTheory GlobalTheory.LocGL GlobalTheory.LocGL.ProjLine
variable {k : Type} [Field k] [ValuativeRel k]
variable [TopologicalSpace k] [IsNonarchimedeanLocalField k]

theorem GlobalTheory.LocGL.ProjLine.exists_eq_sum_ballFn {r R : k} (hr : r ≠ 0) (hle : valuation k r ≤ valuation k R) :
    ∃ T : Finset k, (∀ a ∈ T, valuation k a ≤ valuation k R) ∧
      (valuation k r < valuation k R → 1 < T.card) ∧
      ∀ F : OnePoint k → ℂ, F ∞ = 0 → (∀ x : k, valuation k R < valuation k x → F x = 0) →
        (∀ x b : k, valuation k b ≤ valuation k r → F ((x + b : k) : OnePoint k) = F x) →
        F = ∑ a ∈ T, F a • ballFn a r := by sorry
