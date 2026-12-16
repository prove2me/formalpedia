-- Prove2me | Theorems.hex_9e.hex_d3.Thm_GlobalTheory_ReducedFibre_pow_notMem_maximalIdeal_pow_succ
-- name    : GlobalTheory.ReducedFibre.pow_notMem_maximalIdeal_pow_succ
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T10:55:31.395833+00:00
-- url     : https://prove2.me/theorems/9ed3e050-300e-585b-b920-bf06242f5fac
-- title:
--   Reduced Fibre: pow not Mem maximal Ideal pow succ
-- statement:
--   The Reduced Fibre construction uses the pow not Mem maximal Ideal pow succ property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PowNotMemMaximalIdealPowSucc.lean#L15-L25
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PowNotMemMaximalIdealPowSucc.lean#L15-L25

import Mathlib
import Definitions.hex_cc.hex_b9.Def_Development_AbelianVarietyTheory_Definitions_Divisors_TorMatch
import Definitions.hex_21.hex_23.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_RangeAlgebraMapEqIInfDiscreteValuationSubring
import Definitions.hex_28.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PowNotMemMaximalIdealPowSucc
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.AnForm.R
open GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.ZM GlobalTheory.SiegelTor GlobalTheory.ZH
open scoped CategoryTheory.Obj
open GlobalTheory.Poinc GlobalTheory.Poinc.Eq8 Formalism.L2.Pj
open scoped TensorProduct
attribute [local instance] Over.cartesianMonoidalCategory
open Classical
open GlobalTheory GlobalTheory.ReducedFibre

theorem GlobalTheory.ReducedFibre.pow_notMem_maximalIdeal_pow_succ {R : Type*} [CommRing R] [IsLocalRing R] {π : R}
    (hπ : maximalIdeal R = Ideal.span {π}) (hreg : π ∈ nonZeroDivisors R) (k : ℕ) :
    π ^ k ∉ maximalIdeal R ^ (k + 1) := by sorry
