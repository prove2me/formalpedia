-- Prove2me | Theorems.hex_62.hex_1b.Thm_GlobalTheory_CompanionTheory_Ar_Top_RootNum_num_eq
-- name    : GlobalTheory.CompanionTheory.Ar.Top.RootNum.num_eq
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T09:30:26.273725+00:00
-- url     : https://prove2.me/theorems/621b21b6-549d-5526-8930-ceffa7eeb97b
-- title:
--   Root Num: num eq
-- statement:
--   The Root Num construction uses the num eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/DivisibilityProofs/RealTowerArithAgreement.lean#L269-L290
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/DivisibilityProofs/RealTowerArithAgreement.lean#L269-L290

import Mathlib
import Definitions.hex_3e.hex_28.Def_Development_AutomorphicSpectrum_Definitions_DivisibilityTowers_RefLinked
import Definitions.hex_23.hex_f7.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterSt
import Definitions.hex_2b.hex_84.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_ArithmeticIntersectionMultilinearPolarStatement
import Definitions.hex_c3.hex_71.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_FunctionalProductLinearFormsStatement
import Definitions.hex_a7.hex_22.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_MonomialLinesPermutationStatement
import Definitions.hex_e5.hex_b4.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_AssemblyBase
import Definitions.hex_48.hex_d5.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_PResAboveCover
import Definitions.hex_8c.hex_cf.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_RealTowerArithAgreement
import Theorems.hex_c5.hex_4a.Thm_GlobalTheory_CompanionTheory_Ar_PB_Realis_num_eq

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
variable {M II} {S : PB.AnSys (dimFl Ψ N) (Option (Ψ × Fin N))} {n : ℕ}

theorem GlobalTheory.CompanionTheory.Ar.Top.RootNum.num_eq (hL : ReciprocityTheory.ChartRestriction.G.AI.I2.MetricLocalStatement) (hII : IsFullIntersectionSystem II)
    (R : RealTie M S n) (lam : Wt Ψ N) (s t : ℝ) (ht0 : 0 < t) (ht : t ≤ S.t₀) :
    (n : ℝ) * M.arFun II t (linA lam s ^ (dimFl Ψ N + 1)) =
      eval (PB.gapS (fun x => lam x.1 x.2) (s / M.kA)) (R.Re.FT II t) := by sorry
