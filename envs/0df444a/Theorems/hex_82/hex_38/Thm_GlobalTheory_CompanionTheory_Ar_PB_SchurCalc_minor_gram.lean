-- Prove2me | Theorems.hex_82.hex_38.Thm_GlobalTheory_CompanionTheory_Ar_PB_SchurCalc_minor_gram
-- name    : GlobalTheory.CompanionTheory.Ar.PB.SchurCalc.minor_gram
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T08:56:24.669355+00:00
-- url     : https://prove2.me/theorems/8238cc6f-a959-579a-b5a6-4f87ff97491c
-- title:
--   Schur Calc: minor gram
-- statement:
--   The Schur Calc construction uses the minor gram property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/MinorIJEqSubmatrix.lean#L313-L317
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/MinorIJEqSubmatrix.lean#L313-L317

import Mathlib
import Definitions.hex_d9.hex_70.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_Pull1
import Definitions.hex_99.hex_f2.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_IsPeriodOn
import Definitions.hex_2b.hex_9f.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_BlockDiagonalMinorVanishing
import Definitions.hex_f9.hex_45.Def_ReciprocityTheory_SemistableReduction_SemiContractA
import Definitions.hex_c2.hex_0d.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_MinorIJEqSubmatrix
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
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.PB GlobalTheory.CompanionTheory.Ar.PB.SchurCalc
variable {N : ℕ}

theorem GlobalTheory.CompanionTheory.Ar.PB.SchurCalc.minor_gram {G h : Matrix (Fin N) (Fin N) ℂ} {I : Finset (Fin N)} (hG : ∀ k c, c ∈ I → k ∉ I → G k c = 0)
    (hh : ∀ k c, c ∈ I → k ∉ I → h k c = 0) :
    minorIJ (hᴴ * G * h) I I = star (minorIJ h I I) * minorIJ G I I * minorIJ h I I := by sorry
