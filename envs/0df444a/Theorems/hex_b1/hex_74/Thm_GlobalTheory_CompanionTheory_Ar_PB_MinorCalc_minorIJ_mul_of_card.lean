-- Prove2me | Theorems.hex_b1.hex_74.Thm_GlobalTheory_CompanionTheory_Ar_PB_MinorCalc_minorIJ_mul_of_card
-- name    : GlobalTheory.CompanionTheory.Ar.PB.MinorCalc.minorIJ_mul_of_card
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T08:47:34.928592+00:00
-- url     : https://prove2.me/theorems/b1741430-0835-53bc-b8e3-95fc10888962
-- title:
--   Minor Calc: minor IJ mul of card
-- statement:
--   The Minor Calc construction uses the minor IJ mul of card property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/BlockDiagonalMinorVanishing.lean#L25-L36
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/BlockDiagonalMinorVanishing.lean#L25-L36

import Mathlib
import Definitions.hex_d9.hex_70.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_Pull1
import Definitions.hex_99.hex_f2.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_IsPeriodOn
import Definitions.hex_3f.hex_2e.Def_GroundTheory_PAdicHodge_SlopeCauchyBinet
import Definitions.hex_2b.hex_9f.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_BlockDiagonalMinorVanishing
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial MeasureTheory Filter Topology Matrix ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M ReciprocityTheory.AnForm.P ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI.I1 ReciprocityTheory.ChartRestriction.G.AI.I2 ReciprocityTheory.ChartRestriction.G.AI.I4 GlobalTheory.CompanionTheory.Ar.PB GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.LowerBoundFree
open scoped ComplexOrder Classical
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.PB GlobalTheory.CompanionTheory.Ar.PB.MinorCalc
variable {R : Type} [CommRing R] {N : ℕ}

theorem GlobalTheory.CompanionTheory.Ar.PB.MinorCalc.minorIJ_mul_of_card (T h : Matrix (Fin N) (Fin N) R) (I J : Finset (Fin N)) (k : ℕ) (hI : I.card = k)
    (hJ : J.card = k) :
    minorIJ (T * h) I J = ∑ s : GroundTheory.PAdicHodge.KSubset N k, minorIJ T I s.1 * minorIJ h s.1 J := by sorry
