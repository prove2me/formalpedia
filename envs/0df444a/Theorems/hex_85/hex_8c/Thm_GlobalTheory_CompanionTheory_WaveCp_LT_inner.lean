-- Prove2me | Theorems.hex_85.hex_8c.Thm_GlobalTheory_CompanionTheory_WaveCp_LT_inner
-- name    : GlobalTheory.CompanionTheory.WaveCp.LT_inner
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T22:29:55.130778+00:00
-- url     : https://prove2.me/theorems/858cec40-bed3-52aa-a2e6-7b0738a8c846
-- title:
--   Wave Cp: LT inner
-- statement:
--   The Wave Cp construction uses the LT inner property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LTLTInv.lean#L32-L34
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LTLTInv.lean#L32-L34

import Definitions.hex_bc.hex_f6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_InnerToL
import Definitions.hex_a3.hex_c8.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LTLTInv
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Finset
open scoped ContDiff ComplexConjugate InnerProductSpace ENNReal
open PositivityTheory.RgBcC GlobalTheory.CompanionTheory.WaveCp
open PositivityTheory.RgTw (Mat G)
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.WaveCp
variable {n : ℕ} [MeasurableSpace (G n)] [BorelSpace (G n)] (μ : Measure (G n)) [μ.IsHaarMeasure]
  {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]

theorem GlobalTheory.CompanionTheory.WaveCp.LT_inner (x : G n) (u v : Lp V 2 μ) : ⟪LT μ x u, LT μ x v⟫_ℂ = ⟪u, v⟫_ℂ := by sorry
