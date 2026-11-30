-- Prove2me | Theorems.hex_a8.hex_16.Thm_GlobalTheory_CompanionTheory_Ar_PB_SchurCalc_det_compress
-- name    : GlobalTheory.CompanionTheory.Ar.PB.SchurCalc.det_compress
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T08:57:26.695237+00:00
-- url     : https://prove2.me/theorems/a8167f6a-6f30-5414-8916-ca213e095127
-- title:
--   Schur Calc: det compress
-- statement:
--   The Schur Calc construction uses the det compress property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/MinorIJEqSubmatrix.lean#L54-L67
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/MinorIJEqSubmatrix.lean#L54-L67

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

theorem GlobalTheory.CompanionTheory.Ar.PB.SchurCalc.det_compress {k : ℕ} {m : Type} [Fintype m] [DecidableEq m]
    (A : Matrix (Fin k) (Fin k) ℂ) (hA : IsUnit A.det)
    (B : Matrix (Fin k) (Fin 2) ℂ) (Cc : Matrix (Fin 2) (Fin k) ℂ) (D : Matrix (Fin 2) (Fin 2) ℂ)
    (w' w : Matrix (Fin 2) m ℂ) :
    ((fromBlocks (1 : Matrix (Fin k) (Fin k) ℂ) 0 0 w')ᴴ * fromBlocks A B Cc D *
      fromBlocks (1 : Matrix (Fin k) (Fin k) ℂ) 0 0 w).det =
      A.det * (w'ᴴ * (D - Cc * A⁻¹ * B) * w).det := by sorry
