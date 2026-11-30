-- Prove2me | Theorems.hex_6a.hex_a2.Thm_GlobalTheory_LKCx_real_comb_integralBasis_eq_zero
-- name    : GlobalTheory.LKCx.real_comb_integralBasis_eq_zero
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T20:19:21.979751+00:00
-- url     : https://prove2.me/theorems/6aa20258-33bd-5ee3-80fc-7a4fc52c132f
-- title:
--   LKCx: real comb integral Basis eq zero
-- statement:
--   The LKCx construction uses the real comb integral Basis eq zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/GenericIntersectionEqualsPointsIntegral.lean#L13-L25
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/GenericIntersectionEqualsPointsIntegral.lean#L13-L25

import Mathlib
import Definitions.hex_5b.hex_eb.Def_Development_AbelianVarietyTheory_Definitions_Divisors_MinpolyIrreducibleNatDegreeOfRankOne
import Definitions.hex_ae.hex_a2.Def_GroundTheory_Brauer_TensorSimple
import Definitions.hex_0b.hex_73.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GenericIntersectionEqualsPointsIntegral
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix NumberField GlobalTheory.LKTrip GlobalTheory.LKRes GlobalTheory.LKMid GlobalTheory.LKCount GlobalTheory.LKCx
open scoped TensorProduct Classical
noncomputable section
open GlobalTheory GlobalTheory.LKCx
variable {p : ℕ} [Fact p.Prime]

theorem GlobalTheory.LKCx.real_comb_integralBasis_eq_zero {K : Type} [Field K] [NumberField K] [IsTotallyComplex K]
    (r : Module.Free.ChooseBasisIndex ℤ (𝓞 K) → ℝ)
    (h : ∀ w : InfinitePlace K, ∑ i, (r i : ℂ) * w.embedding (integralBasis K i) = 0) : r = 0 := by sorry
