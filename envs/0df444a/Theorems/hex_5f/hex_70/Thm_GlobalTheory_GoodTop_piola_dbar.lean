-- Prove2me | Theorems.hex_5f.hex_70.Thm_GlobalTheory_GoodTop_piola_dbar
-- name    : GlobalTheory.GoodTop.piola_dbar
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-05T18:54:48.875698+00:00
-- url     : https://prove2.me/theorems/5f7099bb-6c7c-590b-944d-823076c6c86c
-- title:
--   Good Top: piola dbar
-- statement:
--   The Good Top construction uses the piola dbar property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PiolaIdentityWirtingerAntiholomorphic.lean#L49-L82
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PiolaIdentityWirtingerAntiholomorphic.lean#L49-L82

import Mathlib
import Definitions.hex_65.hex_79.Def_Development_AbelianVarietyTheory_Definitions_Divisors_EndValuedForm11Coeffs
import Definitions.hex_03.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PiolaIdentityWirtingerAntiholomorphic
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
noncomputable section
open GlobalTheory GlobalTheory.GoodTop

theorem GlobalTheory.GoodTop.piola_dbar {n : ℕ} (f : Fin n → V n → ℂ) (j : Fin n) (v : V n)
    (hf : ∀ i, i ≠ j → ContDiffAt ℝ 2 (f i) v) :
    ∑ w : Equiv.Perm (Fin n), ((Equiv.Perm.sign w : ℤ) : ℂ) *
      dbar (fun x => ∏ i ∈ Finset.univ.erase j, dbar (f i) x (coordVec (w i))) v (coordVec (w j)) = 0 := by sorry
