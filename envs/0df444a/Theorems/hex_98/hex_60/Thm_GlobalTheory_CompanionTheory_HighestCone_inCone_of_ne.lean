-- Prove2me | Theorems.hex_98.hex_60.Thm_GlobalTheory_CompanionTheory_HighestCone_inCone_of_ne
-- name    : GlobalTheory.CompanionTheory.HighestCone.inCone_of_ne
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T13:22:50.893998+00:00
-- url     : https://prove2.me/theorems/98600777-d647-548b-aae2-83fd6c254320
-- title:
--   Highest Cone: in Cone of ne
-- statement:
--   The Highest Cone construction uses the in Cone of ne property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/HighestWeightMemCone.lean#L114-L134
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/HighestWeightMemCone.lean#L114-L134

import Mathlib
import Definitions.hex_12.hex_74.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_OrderedCechToCatCochainsOneApplyValueAtSubset
import Definitions.hex_d8.hex_b4.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HighestWeightMemCone
import Theorems.hex_28.hex_ba.Thm_Formalism_FrobeniusOrbits_Final_f1

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Finset MeasureTheory
open scoped ContDiff ComplexConjugate InnerProductSpace
open PositivityTheory.RgBcC PositivityTheory.RgBcC.Real PositivityTheory.RgBcC.RealD
open PositivityTheory.RgTw (Mat)
open GlobalTheory.CompanionTheory.GLK (e1 e2 f1)
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.HighestCone
variable {n : ℕ} {V : Type} [AddCommGroup V] [Module ℂ V] {K : Fin n → Fin n → Module.End ℂ V}

theorem GlobalTheory.CompanionTheory.HighestCone.inCone_of_ne (lev : Fin n → ℕ) (ev : V →ₗ[ℂ] ℂ) (μ ν : Fin n → ℝ)
    (hev : ∀ a v, ev (K a a v) = (μ a : ℂ) * ev v) (c : Fin n → Fin n → ℕ)
    (hc : ∀ a b, c a b ≠ 0 → lev b < lev a) (y : V)
    (hy : ∀ t, K t t y = (((ν t + shift c t : ℝ)) : ℂ) • y) (hne : ev y ≠ 0) :
    inCone lev (ν - μ) := by sorry
