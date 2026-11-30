-- Prove2me | Theorems.hex_86.hex_7e.Thm_GlobalTheory_CompanionTheory_SobSecK_Rw_append
-- name    : GlobalTheory.CompanionTheory.SobSecK.Rw_append
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T01:47:43.115153+00:00
-- url     : https://prove2.me/theorems/867ebb05-83c3-5484-8912-e7edf69ab4c3
-- title:
--   Sob Sec K: Rw append
-- statement:
--   The Sob Sec K construction uses the Rw append property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/RightWordL2LaplacianBound.lean#L33-L38
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/RightWordL2LaplacianBound.lean#L33-L38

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

theorem GlobalTheory.CompanionTheory.SobSecK.Rw_append (w w' : List (Ix n)) (f : Mat n → V) : Rw w' (Rw w f) = Rw (w' ++ w) f := by sorry
