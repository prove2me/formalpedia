-- Prove2me | Theorems.hex_a7.hex_b8.Thm_GlobalTheory_GoodTop_det_dbar_eq_sum_dbar
-- name    : GlobalTheory.GoodTop.det_dbar_eq_sum_dbar
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T01:37:24.605464+00:00
-- url     : https://prove2.me/theorems/a7b8e4f0-bd5c-5bac-bbfc-03e4a163ff3a
-- title:
--   Good Top: det dbar eq sum dbar
-- statement:
--   The Good Top construction uses the det dbar eq sum dbar property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DetWirtingerAntiholomorphicDerivEqSum.lean#L11-L29
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DetWirtingerAntiholomorphicDerivEqSum.lean#L11-L29

import Mathlib
import Definitions.hex_65.hex_79.Def_Development_AbelianVarietyTheory_Definitions_Divisors_EndValuedForm11Coeffs
import Definitions.hex_07.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PiolaIdentityWirtingerAntiholomorphicStatement
import Definitions.hex_8f.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DetWirtingerAntiholomorphicDerivEqSum
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Filter Topology GlobalTheory GlobalTheory.Cartier GlobalTheory.ProjVar GlobalTheory.CxPts GlobalTheory.ChartGlue GlobalTheory.FlagBundle GlobalTheory.HermFrame GlobalTheory.GoodMetric GlobalTheory.GoodTop
open ReciprocityTheory.L2DbarEstimates (V)
open scoped ContDiff Matrix
open GlobalTheory GlobalTheory.GoodTop

theorem GlobalTheory.GoodTop.det_dbar_eq_sum_dbar : ∀ {n : ℕ} (f : Fin n → V n → ℂ) (j : Fin n) (v : V n), (∀ i, ContDiffAt ℝ 2 (f i) v) → (Matrix.of fun i b => dbar (f i) v (coordVec b)).det = ∑ w : Equiv.Perm (Fin n), ((Equiv.Perm.sign w : ℤ) : ℂ) * dbar (fun x => f j x * ∏ i ∈ Finset.univ.erase j, dbar (f i) x (coordVec (w i))) v (coordVec (w j)) := by sorry
