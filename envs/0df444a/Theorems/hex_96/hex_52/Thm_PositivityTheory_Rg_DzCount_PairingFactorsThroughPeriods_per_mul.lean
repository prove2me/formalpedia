-- Prove2me | Theorems.hex_96.hex_52.Thm_PositivityTheory_Rg_DzCount_PairingFactorsThroughPeriods_per_mul
-- name    : PositivityTheory.Rg.DzCount.PairingFactorsThroughPeriods.per_mul
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T06:53:36.78564+00:00
-- url     : https://prove2.me/theorems/965215f0-f8b0-544c-8f44-ca9a2a731fbe
-- title:
--   Pairing Factors Through Periods: per mul
-- statement:
--   The Pairing Factors Through Periods construction uses the per mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/GaloisPermutationReps/SubquotientEquivalence/PairingFactorsThroughPeriods.lean#L18-L21
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/GaloisPermutationReps/SubquotientEquivalence/PairingFactorsThroughPeriods.lean#L18-L21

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

theorem PositivityTheory.Rg.DzCount.PairingFactorsThroughPeriods.per_mul {q n : ℕ} {z : ℂ} (h : z ^ q ^ n = z) (k : ℕ) : z ^ q ^ (n * k) = z := by sorry
