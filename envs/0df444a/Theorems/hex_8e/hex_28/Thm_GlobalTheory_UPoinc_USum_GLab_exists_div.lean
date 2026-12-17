-- Prove2me | Theorems.hex_8e.hex_28.Thm_GlobalTheory_UPoinc_USum_GLab_exists_div
-- name    : GlobalTheory.UPoinc.USum.GLab.exists_div
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T04:17:46.472589+00:00
-- url     : https://prove2.me/theorems/8e2805d4-76b9-5649-9ec1-6bab623b5811
-- title:
--   GLab: exists div
-- statement:
--   The GLab construction uses the exists div property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SameOfUSame.lean#L115-L148
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SameOfUSame.lean#L115-L148

import Mathlib
import Definitions.hex_52.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MapInverseNatCast
import Definitions.hex_eb.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLatticeIsoOfTwoPadicAlgClUniformisationsStatement
import Definitions.hex_ed.hex_23.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UniformisedPointOverLabelPowRNEqOne
import Definitions.hex_54.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_UTorsClosed
import Definitions.hex_ee.hex_fd.Def_Development_AbelianVarietyTheory_Counterexamples_ModuliSurvey_DeltaIsGreatest
import Definitions.hex_77.hex_99.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ThetaConstantBoundedByShortestVector
import Definitions.hex_13.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_UnitThetaConstantsGenerateIntegralTorsion
import Definitions.hex_ec.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_WeightSpaceValuesIntegralTorsionBoundShortestVec
import Definitions.hex_cb.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeightPartAttainsBoundUniqueShortestVectorStatement
import Definitions.hex_ac.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SameOfUSame
import Theorems.hex_9e.hex_28.Thm_GlobalTheory_SecLift_exists_div
import Theorems.hex_93.hex_db.Thm_GlobalTheory_TateSeq_exists_div
import Theorems.hex_79.hex_2b.Thm_GlobalTheory_TwistSplit_exists_div
import Theorems.hex_de.hex_67.Thm_ReciprocityTheory_ChartRestriction_G_DVR_TG_exists_div
import Theorems.hex_f4.hex_5e.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_exists_div
import Theorems.hex_8c.hex_ff.Thm_ReciprocityTheory_ChartRestriction_G_H1_SectionDivision_exists_div

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.ZH GlobalTheory.Poinc IsLocalRing
open GlobalTheory GlobalTheory.UPoinc GlobalTheory.UPoinc.USum
variable {o Ω : Type} [CommRing o] [Field Ω] [Algebra o Ω] {S : ThetaSys o Ω} {ρ : S.Real} {M : RatModel o Ω} {p : ℕ}
  [Fact p.Prime] {Y : Type} [AddCommGroup Y] {q : Y → ℝ}

theorem GlobalTheory.UPoinc.USum.GLab.exists_div [ArithBase o Ω] (hd : M.HasDiv S.th) {y : Sp (OO p) ⟶ M.Z} {z : M.Z} (hz : y (cPt p) = z)
    {yy : S.Gam →+ ModN (S.r * S.N) Y} (h : GLab ρ M q (gPt p ≫ y) yy) (hq0 : ∀ x, 0 ≤ q x) {k : ℕ} (hk : 2 ≤ k)
    (hkd : k ∣ S.r * S.N) : ∃ a : S.Gam, k • a = 0 ∧ M.Div S.th a z := by sorry
