-- Prove2me | Theorems.hex_a9.hex_ae.Thm_GlobalTheory_ImageDegree_growth_eq_of_tendsto
-- name    : GlobalTheory.ImageDegree.growth_eq_of_tendsto
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-07T19:02:17.462123+00:00
-- url     : https://prove2.me/theorems/a9aed6ee-2a8a-514c-9982-310730cd6938
-- title:
--   Image Degree: growth eq of tendsto
-- statement:
--   The Image Degree construction uses the growth eq of tendsto property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DegreeImageBirationalLinearSystemEqSelfInt.lean#L22-L38
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DegreeImageBirationalLinearSystemEqSelfInt.lean#L22-L38

import Definitions.hex_63.hex_5e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_JoinCastSucc
import Definitions.hex_a0.hex_1b.Def_ReciprocityTheory_SemistableReduction_TorusL2CauchyInequality
import Definitions.hex_61.hex_29.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_FramedLatticeZeroCycleHeight
import Definitions.hex_22.hex_59.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LeOfRingKrullDimConeIdeal
import Definitions.hex_9f.hex_22.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RankGrowthLimsupOfEventuallyPolynomial
import Definitions.hex_e9.hex_79.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConeDegreeGrowthChowFormIntegrality
import Definitions.hex_ed.hex_db.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ProjPointIdealMemProjComponentsOfIsProjPureDim
import Definitions.hex_ce.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RingKrullDimConeImageOfBirationalLinearSystemStatement
import Definitions.hex_67.hex_82.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_QuotientPieceFinrankLeH0Statement
import Definitions.hex_b0.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RankGrowthLineBundleSectionsLeImageFormsStatement
import Definitions.hex_55.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DegreeImageBirationalLinearSystemEqSelfInt
import Theorems.hex_ae.hex_aa.Thm_ReciprocityTheory_L2DbarEstimates_CkR_ofReal

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField MvPolynomial ReciprocityTheory.MultiplicativeHeights GlobalTheory GlobalTheory.ChowHt GlobalTheory.Adelic GlobalTheory.HSCore GlobalTheory.HSChoice
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open ReciprocityTheory.ChartRestriction.G.Out (nonzeroLocus)
open AlgebraicGeometry Filter GlobalTheory.CompHt
open scoped ENNReal
set_option autoImplicit false
open GlobalTheory GlobalTheory.ImageDegree

theorem GlobalTheory.ImageDegree.growth_eq_of_tendsto (D : ℕ) (r : ℕ → ℕ) {c : ℝ} (hc : 0 ≤ c)
    (h : Tendsto (fun m : ℕ => (r m : ℝ) / (m : ℝ) ^ D) atTop (nhds (c / D.factorial))) :
    growth D (fun m => (r m : ℕ∞)) = ENNReal.ofReal c := by sorry
