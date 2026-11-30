-- Prove2me | Theorems.hex_a9.hex_4d.Thm_GlobalTheory_CompanionTheory_Ar_Small_combLine_h_eq_exp
-- name    : GlobalTheory.CompanionTheory.Ar.Small.combLine_h_eq_exp
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T09:08:21.387156+00:00
-- url     : https://prove2.me/theorems/a94d4155-765b-4847-b9bf-a8b030fa440c
-- title:
--   Small: comb Line h eq exp
-- statement:
--   The Small construction uses the comb Line h eq exp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/CombLineHEqExp.lean#L42-L52
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/CombLineHEqExp.lean#L42-L52

import Mathlib
import Definitions.hex_cb.hex_cb.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_VolumeInputs
import Definitions.hex_4a.hex_3a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovGeometry_MoriwakiSt
import Definitions.hex_38.hex_37.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_CombLineHEqExp
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry ReciprocityTheory.ChartRestriction.G.AI.I1 ReciprocityTheory.ChartRestriction.G.AI.I4 GlobalTheory.CompanionTheory.Ar.Top GlobalTheory.CompanionTheory.Ar.Small Filter Topology
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Small

theorem GlobalTheory.CompanionTheory.Ar.Small.combLine_h_eq_exp {Ψ : Type} [Fintype Ψ] {N : ℕ} (R : RootModel Ψ N) (t : ℝ) (lam : Wt Ψ N) (s : ℝ)
    (q : ℕ) (m : Option (Ψ × Fin N) → ℤ) (hm : ∀ j, (m j : ℝ) = q * R.coef lam s j)
    (z : (Σ k, R.ι k) → ℂ) (hz : ∀ k, ∃ i, z ⟨k, i⟩ ≠ 0) :
    (combLine (R.line t) m).h z = Real.exp (q * R.weight t lam s z) := by sorry
