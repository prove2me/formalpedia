-- Prove2me | Theorems.hex_ba.hex_49.Thm_GlobalTheory_CompanionTheory_Ar_PB_SchurCalc_core
-- name    : GlobalTheory.CompanionTheory.Ar.PB.SchurCalc.core
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T08:57:24.770133+00:00
-- url     : https://prove2.me/theorems/ba49b1cf-d249-54b2-92e9-56c75ad7ac29
-- title:
--   Schur Calc: core
-- statement:
--   The Schur Calc construction uses the core property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/MinorIJEqSubmatrix.lean#L216-L303
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/MinorIJEqSubmatrix.lean#L216-L303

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

theorem GlobalTheory.CompanionTheory.Ar.PB.SchurCalc.core (H : Matrix (Fin N) (Fin N) ℂ) (hH : H.PosDef) (C : Finset (Fin N)) (ca cb : Fin N)
    (hC : ∀ c ∈ C, c < ca) (hab : ca < cb) :
    (∀ r s : Fin 2, schurPlane H C ca cb r s = minorIJ H (insert (![ca, cb] r) C) (insert (![ca, cb] s) C) /
      minorIJ H C C) ∧
    ∀ t : ℂ,
      minorIJ ((1 + Matrix.single cb ca t)ᴴ * H * (1 + Matrix.single cb ca t)) C C = minorIJ H C C ∧
      minorIJ ((1 + Matrix.single cb ca t)ᴴ * H * (1 + Matrix.single cb ca t)) (insert ca C) (insert ca C) =
        minorIJ H C C * herm2 (schurPlane H C ca cb) ![1, t] ![1, t] ∧
      minorIJ ((1 + Matrix.single cb ca t)ᴴ * H * (1 + Matrix.single cb ca t)) (insert cb (insert ca C))
        (insert cb (insert ca C)) = minorIJ H C C * (schurPlane H C ca cb).det := by sorry
