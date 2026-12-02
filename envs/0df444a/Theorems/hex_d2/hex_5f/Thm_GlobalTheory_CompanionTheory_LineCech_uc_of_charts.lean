-- Prove2me | Theorems.hex_d2.hex_5f.Thm_GlobalTheory_CompanionTheory_LineCech_uc_of_charts
-- name    : GlobalTheory.CompanionTheory.LineCech.uc_of_charts
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-02T10:37:32.639359+00:00
-- url     : https://prove2.me/theorems/d25f5b6d-a397-5f93-b927-5d6bbd38235e
-- title:
--   Line Cech: uc of charts
-- statement:
--   The Line Cech construction uses the uc of charts property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ExistsLineDataTwistingSheaf.lean#L214-L224
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ExistsLineDataTwistingSheaf.lean#L214-L224

import Mathlib
import Definitions.hex_d5.hex_09.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_KummerCupProducts_IsKumCoc
import Definitions.hex_f3.hex_a4.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SemiabelianSchemes_CubicalStructures_CubeSymmetricSwapFirst
import Definitions.hex_6c.hex_e0.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_TwistingSheafOneChartEqPreimageStandardChart
import Definitions.hex_a1.hex_98.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsLineDataTwistingSheaf
import Theorems.hex_0d.hex_67.Thm_GlobalTheory_ProjSpace_O1_isLB

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory Limits AlgebraicGeometry TopologicalSpace Opposite
open ReciprocityTheory.ChartRestriction.G.Semi (LB res)
open ReciprocityTheory.ChartRestriction.G.Geo.Tor (PSpace)
open GlobalTheory.ProjSpace (chart O1 O1_isLB ratioUnit)
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.LineCech

theorem GlobalTheory.CompanionTheory.LineCech.uc_of_charts {X V : Scheme.{0}} {L : LB X} {j k : L.ι} (c : V ⟶ (L.U j).toScheme) (d : V ⟶ (L.U k).toScheme)
    (h : (c ≫ Sigma.ι (fun i => (L.U i).toScheme) j) ≫ fc L = (d ≫ Sigma.ι (fun i => (L.U i).toScheme) k) ≫ fc L)
    (e : ⊤ ≤ (c ≫ (L.U j).ι) ⁻¹ᵁ (L.U j ⊓ L.U k)) :
    uc h = pl (c ≫ (L.U j).ι) e (L.g j k) := by sorry
