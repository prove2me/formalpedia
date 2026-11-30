-- Prove2me | Theorems.hex_4b.hex_80.Thm_GlobalTheory_CompanionTheory_KerFc_Uniq_wave_sub
-- name    : GlobalTheory.CompanionTheory.KerFc.Uniq.wave_sub
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T22:01:46.52504+00:00
-- url     : https://prove2.me/theorems/4b805274-b65c-51bc-a0d8-df4c36dc12a2
-- title:
--   Uniq: wave sub
-- statement:
--   The Uniq construction uses the wave sub property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/WaveUniqueness.lean#L66-L79
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/WaveUniqueness.lean#L66-L79

import Mathlib
import Definitions.hex_8c.hex_cc.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FactorRapid
import Definitions.hex_c0.hex_f6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WaveUniqueness
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Finset Filter Topology
open scoped ContDiff ComplexConjugate InnerProductSpace ZeroAtInfty
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.KerFc
open PositivityTheory.RgTw (Mat G)
open PositivityTheory.RgBcC PositivityTheory.RgBcC.Fc
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
open GlobalTheory.CompanionTheory.KerFc.Uniq
variable {n : ℕ}

theorem GlobalTheory.CompanionTheory.KerFc.Uniq.wave_sub (hO : OmFormula) (hR : RCalc) {E : KMod n} {u u' : ℝ → Mat n → E.V} (hu : IsWave E u)
    (hu' : IsWave E u') : IsWave E (fun t => u t - u' t) := by sorry
