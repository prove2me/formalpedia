-- Prove2me | Theorems.hex_b4.hex_d1.Thm_P2M_GlobalTheory_CompanionTheory_WaveCp_Frame_contDiffOn_coeff__d624c3fd452b
-- name    : P2M_GlobalTheory_CompanionTheory_WaveCp_Frame_contDiffOn_coeff__d624c3fd452b
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T12:16:50.740772+00:00
-- url     : https://prove2.me/theorems/b4d1c608-edf8-50ca-8c96-1e2420ae2d35
-- title:
--   P2 M Global Theory Companion Theory Wave Cp Frame cont Diff On coeff  d624c3fd452b: P2 M Global Theory Companion Theory Wave Cp Frame cont Diff On coeff  d624c3fd452b
-- statement:
--   The P2 M Global Theory Companion Theory Wave Cp Frame cont Diff On coeff  d624c3fd452b construction uses the P2 M Global Theory Companion Theory Wave Cp Frame cont Diff On coeff  d624c3fd452b property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ContDiffOnUncurryOfFrame.lean#L57-L59
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ContDiffOnUncurryOfFrame.lean#L57-L59

import Mathlib
import Definitions.hex_bc.hex_f6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_InnerToL
import Definitions.hex_78.hex_b3.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LengthFunctionFactsHold
import Definitions.hex_15.hex_c0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DifferentiableAtOfSmooth
import Definitions.hex_5c.hex_7e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ContDiffOnUncurryOfFrame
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
open scoped ContDiff ComplexConjugate InnerProductSpace ENNReal
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.WaveCp GlobalTheory.CompanionTheory.WaveCp.Frame
open PositivityTheory.RgBcC
open PositivityTheory.RgTw (Mat G)
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {n : ℕ}
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]

theorem P2M_GlobalTheory_CompanionTheory_WaveCp_Frame_contDiffOn_coeff__d624c3fd452b (p : Bool × Fin n × Fin n) (ξ : Mat n) :
    ContDiffOn ℝ ∞ (fun z : ℝ × Mat n => eps p (ξ * z.2⁻¹)) (Set.univ ×ˢ GLs n) := by sorry

alias «GlobalTheory».«CompanionTheory».«WaveCp».«Frame».«contDiffOn_coeff'» := P2M_GlobalTheory_CompanionTheory_WaveCp_Frame_contDiffOn_coeff__d624c3fd452b
