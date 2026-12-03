-- Prove2me | Theorems.hex_b1.hex_a5.Thm_GlobalTheory_CompanionTheory_Ar_Top_RootNum_arFun_lin
-- name    : GlobalTheory.CompanionTheory.Ar.Top.RootNum.arFun_lin
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T09:30:19.814734+00:00
-- url     : https://prove2.me/theorems/b1a50747-ac85-5f7e-bfa5-b1e3b51e87e3
-- title:
--   Root Num: ar Fun lin
-- statement:
--   The Root Num construction uses the ar Fun lin property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/DivisibilityProofs/RealTowerArithAgreement.lean#L234-L253
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/DivisibilityProofs/RealTowerArithAgreement.lean#L234-L253

import Mathlib
import Definitions.hex_3e.hex_28.Def_Development_AutomorphicSpectrum_Definitions_DivisibilityTowers_RefLinked
import Definitions.hex_23.hex_f7.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterSt
import Definitions.hex_2b.hex_84.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_ArithmeticIntersectionMultilinearPolarStatement
import Definitions.hex_c3.hex_71.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_FunctionalProductLinearFormsStatement
import Definitions.hex_a7.hex_22.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_MonomialLinesPermutationStatement
import Definitions.hex_e5.hex_b4.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_AssemblyBase
import Definitions.hex_48.hex_d5.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_PResAboveCover
import Definitions.hex_8c.hex_cf.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_RealTowerArithAgreement
import Theorems.hex_09.hex_12.Thm_P2M_GroundTheory_Heights__Heights_PlaneSliceMass_line_ae198cc5be7f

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
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Top GlobalTheory.CompanionTheory.Ar.Top.RootNum
variable {Ψ : Type} [Fintype Ψ] [DecidableEq Ψ] {N : ℕ}
variable (M : RootModel Ψ N) (II : IntersectionSystem)

theorem GlobalTheory.CompanionTheory.Ar.Top.RootNum.arFun_lin (hII : IsFullIntersectionSystem II) (lam : Wt Ψ N) (s t : ℝ) :
    M.arFun II t (linA lam s ^ (dimFl Ψ N + 1)) =
      (∑ w : Fin (dimFl Ψ N + 1) → Option (Ψ × Fin N), (∏ k, M.coef lam s (w k)) *
        II M.K M.ι M.P (dimFl Ψ N + 1) (fun r => M.line t (w r))) / M.δ := by sorry
