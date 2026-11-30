-- Prove2me | Theorems.hex_58.hex_28.Thm_GlobalTheory_CompanionTheory_RCalc_Tc_apply
-- name    : GlobalTheory.CompanionTheory.RCalc.Tc_apply
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T16:11:57.711027+00:00
-- url     : https://prove2.me/theorems/5828c84b-d3c0-4c0b-b971-27483b42ee79
-- title:
--   RCalc: Tc apply
-- statement:
--   The RCalc construction uses the Tc apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/UnitaryMemGLs.lean#L119-L127
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/UnitaryMemGLs.lean#L119-L127

import Mathlib
import Definitions.hex_d3.hex_10.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ConjSingleApply
import Definitions.hex_ea.hex_a4.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnitaryMemGLs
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
open scoped ContDiff ComplexConjugate
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RCalc
open PositivityTheory.RgTw (Mat G)
open PositivityTheory.RgBcC
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {n : ℕ} {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]

theorem GlobalTheory.CompanionTheory.RCalc.Tc_apply (s : Bool) (a b : Fin n) (h : Sm n V) {g : Mat n} (hg : g ∈ GLs n) :
    (Tc (DA n V) s a b h).1 g = Eu s a b h.1 g := by sorry
