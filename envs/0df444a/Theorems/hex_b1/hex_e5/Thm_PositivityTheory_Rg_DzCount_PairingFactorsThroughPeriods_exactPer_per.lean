-- Prove2me | Theorems.hex_b1.hex_e5.Thm_PositivityTheory_Rg_DzCount_PairingFactorsThroughPeriods_exactPer_per
-- name    : PositivityTheory.Rg.DzCount.PairingFactorsThroughPeriods.exactPer_per
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T06:53:34.241212+00:00
-- url     : https://prove2.me/theorems/b1e5225f-b821-5dee-8d45-f07a6fe9286b
-- title:
--   Pairing Factors Through Periods: exact Per per
-- statement:
--   The Pairing Factors Through Periods construction uses the exact Per per property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/GaloisPermutationReps/SubquotientEquivalence/PairingFactorsThroughPeriods.lean#L14-L16
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/GaloisPermutationReps/SubquotientEquivalence/PairingFactorsThroughPeriods.lean#L14-L16

import Mathlib
import Definitions.hex_13.hex_a8.Def_Development_WeilBound_RepresentationTheoryGL_GaloisPermutationReps_SubquotientEquivalence_IsTypeMap
import Definitions.hex_a1.hex_c3.Def_Development_WeilBound_RepresentationTheoryGL_GaloisPermutationReps_SubquotientEquivalence_PairingFactorsThroughPeriods
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain ValuativeRel Matrix Polynomial
open Formalism.ConjugateSelfDual ReciprocityTheory.Gal
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.LocGL GlobalTheory.WeilDeligne GlobalTheory.LocLanglands
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.DzCount
open PositivityTheory.Rg.DzCount.PairingFactorsThroughPeriods

theorem PositivityTheory.Rg.DzCount.PairingFactorsThroughPeriods.exactPer_per {q n : ℕ} {z : ℂ} (h : ExactPer q n z) : z ^ q ^ n = z := by sorry
