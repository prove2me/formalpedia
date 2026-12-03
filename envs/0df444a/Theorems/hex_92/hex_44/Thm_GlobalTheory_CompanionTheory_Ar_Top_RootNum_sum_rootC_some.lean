-- Prove2me | Theorems.hex_92.hex_44.Thm_GlobalTheory_CompanionTheory_Ar_Top_RootNum_sum_rootC_some
-- name    : GlobalTheory.CompanionTheory.Ar.Top.RootNum.sum_rootC_some
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T09:30:08.049331+00:00
-- url     : https://prove2.me/theorems/92442aae-19d0-57e0-bb47-c180a94c25ac
-- title:
--   Root Num: sum root C some
-- statement:
--   The Root Num construction uses the sum root C some property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/DivisibilityProofs/RealTowerArithAgreement.lean#L87-L97
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/DivisibilityProofs/RealTowerArithAgreement.lean#L87-L97

import Mathlib
import Definitions.hex_3e.hex_28.Def_Development_AutomorphicSpectrum_Definitions_DivisibilityTowers_RefLinked
import Definitions.hex_23.hex_f7.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterSt
import Definitions.hex_2b.hex_84.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_ArithmeticIntersectionMultilinearPolarStatement
import Definitions.hex_c3.hex_71.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_FunctionalProductLinearFormsStatement
import Definitions.hex_a7.hex_22.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_MonomialLinesPermutationStatement
import Definitions.hex_e5.hex_b4.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_AssemblyBase
import Definitions.hex_48.hex_d5.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_PResAboveCover
import Definitions.hex_8c.hex_cf.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_RealTowerArithAgreement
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

theorem GlobalTheory.CompanionTheory.Ar.Top.RootNum.sum_rootC_some {A : Type} [AddCommGroup A] (g : Option (Ψ × Fin N) → A) (a : Ψ × Fin N → A)
    (hg : ∀ τ k, g (some (τ, k)) = -∑ l ∈ Finset.Iic k, a (τ, l)) (p : Ψ × Fin N) :
    ∑ b, rootC (some p) b • g b = a p := by sorry
