-- Prove2me | Theorems.hex_50.hex_da.Thm_GlobalTheory_CompanionTheory_Ar_Top_ConvergenceI2_sum_shift_le
-- name    : GlobalTheory.CompanionTheory.Ar.Top.ConvergenceI2.sum_shift_le
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T09:59:33.589+00:00
-- url     : https://prove2.me/theorems/50daf7d4-e49f-5ac5-8713-0498b5495013
-- title:
--   Convergence I2: sum shift le
-- statement:
--   The Convergence I2 construction uses the sum shift le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/DivisibilityProofs/RealTowerConvI2.lean#L13-L35
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/DivisibilityProofs/RealTowerConvI2.lean#L13-L35

import Mathlib
import Definitions.hex_59.hex_f7.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_AgreementPos
import Definitions.hex_3e.hex_28.Def_Development_AutomorphicSpectrum_Definitions_DivisibilityTowers_RefLinked
import Definitions.hex_23.hex_f7.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterSt
import Definitions.hex_e3.hex_46.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_RealTowerArithAgreementStatement
import Definitions.hex_57.hex_fc.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_RealTowerConvI2
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo Filter Topology GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Top
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Top GlobalTheory.CompanionTheory.Ar.Top.ConvergenceI2

theorem GlobalTheory.CompanionTheory.Ar.Top.ConvergenceI2.sum_shift_le {N : ℕ} (l : Fin N → ℝ) :
    ∑ i : Fin N, (if h : (i : ℕ) + 1 < N then |l ⟨(i : ℕ) + 1, h⟩| else 0) ≤ ∑ i, |l i| := by sorry
