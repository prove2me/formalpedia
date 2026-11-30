-- Prove2me | Theorems.hex_57.hex_5e.Thm_GlobalTheory_OscExpDeriv_coeff_expPS_eq_sum
-- name    : GlobalTheory.OscExpDeriv.coeff_expPS_eq_sum
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T01:07:37.954137+00:00
-- url     : https://prove2.me/theorems/575eb16b-d3cb-5cf6-a1c0-a9d6fc1ab7d5
-- title:
--   Osc Exp Deriv: coeff exp PS eq sum
-- statement:
--   The Osc Exp Deriv construction uses the coeff exp PS eq sum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/CoeffPowEqZeroOfDegreeLt.lean#L27-L34
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/CoeffPowEqZeroOfDegreeLt.lean#L27-L34

import Mathlib
import Definitions.hex_5f.hex_77.Def_Formalism_LocalRingCardinality_DataTheta
import Definitions.hex_81.hex_33.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_OscActMonomialOfUnique
import Definitions.hex_87.hex_36.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsNegBaseY
import Definitions.hex_ec.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CoeffPowEqZeroOfDegreeLt
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH GlobalTheory.Mem.Osc GlobalTheory.OscGauss Matrix
open scoped ComplexOrder
open GlobalTheory GlobalTheory.OscExpDeriv

theorem GlobalTheory.OscExpDeriv.coeff_expPS_eq_sum {σ : Type} [DecidableEq σ] (q : MvPolynomial σ ℂ)
    (hq : MvPolynomial.coeff 0 q = 0) (γ : σ →₀ ℕ) (N : ℕ) (hN : γ.degree < N) :
    MvPowerSeries.coeff γ (expPS q) =
      ∑ n ∈ Finset.range N, MvPolynomial.coeff γ (q ^ n) / (n.factorial : ℂ) := by sorry
