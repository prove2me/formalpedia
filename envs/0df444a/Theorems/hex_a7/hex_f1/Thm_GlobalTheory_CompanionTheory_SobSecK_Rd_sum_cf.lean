-- Prove2me | Theorems.hex_a7.hex_f1.Thm_GlobalTheory_CompanionTheory_SobSecK_Rd_sum_cf
-- name    : GlobalTheory.CompanionTheory.SobSecK.Rd_sum_cf
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T02:32:46.53429+00:00
-- url     : https://prove2.me/theorems/a7f16839-d64f-4a51-b6bf-a27fdad798b8
-- title:
--   Sob Sec K: Rd sum cf
-- statement:
--   The Sob Sec K construction uses the Rd sum cf property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/RightWordL2LaplacianBound.lean#L73-L79
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/RightWordL2LaplacianBound.lean#L73-L79

import Mathlib
import Definitions.hex_8a.hex_b4.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CompactSupportApplyClm
import Definitions.hex_b2.hex_66.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RightWordL2LaplacianBound
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Finset
open scoped ContDiff ComplexConjugate InnerProductSpace
open PositivityTheory.RgBcC GlobalTheory.CompanionTheory.WaveK GlobalTheory.CompanionTheory.WaveSpd
open PositivityTheory.RgTw (Mat G)
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SobSecK
variable {n : ℕ}
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]

theorem GlobalTheory.CompanionTheory.SobSecK.Rd_sum_cf (M : Mat n) (f : Mat n → V) (g : Mat n) :
    Rd M f g = ∑ p : Ix n, ((cf M p : ℝ) : ℂ) • Rd (bs p) f g := by sorry
