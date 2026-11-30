-- Prove2me | Theorems.hex_6a.hex_97.Thm_GlobalTheory_ArchMetricCompare_val_rigPull
-- name    : GlobalTheory.ArchMetricCompare.val_rigPull
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T13:14:19.474216+00:00
-- url     : https://prove2.me/theorems/6a977d31-8da5-5f60-bcb6-59796a4fc6b3
-- title:
--   Arch Metric Compare: val rig Pull
-- statement:
--   The Arch Metric Compare construction uses the val rig Pull property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/HeightProofs/IsValLineLogNormAtIffEmbedding.lean#L66-L74
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/HeightProofs/IsValLineLogNormAtIffEmbedding.lean#L66-L74

import Mathlib
import Definitions.hex_b8.hex_e7.Def_Formalism_LocalToGlobal_ProjectiveLattices_ArchimedeanQuadraticData_ArchimedeanUniqueness_MetricDef
import Definitions.hex_33.hex_36.Def_Development_AbelianVarietyTheory_BlockTheory_HeightDefect_L2SquaredNorms
import Definitions.hex_b2.hex_22.Def_Development_AbelianVarietyTheory_Statements_FundamentalDomains_ExistsIsAddFundamentalDomain
import Definitions.hex_6e.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_ToricGeometry_TangentBijectionOfValues
import Definitions.hex_be.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_IsAbelianSchemeOfIsGrpPullback
import Definitions.hex_e1.hex_5c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FirstCohomology_DimSplitPf
import Definitions.hex_52.hex_87.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_IsValLineLogNormAtIffEmbedding
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.ArchMetricCompare
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj MeasureTheory NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj Formalism.L2.Pj.QAt.Arch GlobalTheory.IndefiniteRowSideFullHecke.L2SquaredNorms
open Filter Topology
attribute [local instance] Over.cartesianMonoidalCategory
variable {X Y : Scheme.{0}}

theorem GlobalTheory.ArchMetricCompare.val_rigPull {G : Over X} [GrpObj G] [IsCommMonObj G] {G' : Over (Sp ℂ)} [GrpObj G'] [IsCommMonObj G']
    {L : LB G.left} {φ : G'.left ⟶ G.left}
    {y : Sp ℂ ⟶ X} (he : eSec G' ≫ φ = y ≫ eSec G) (r : LB.Gen (L.pull (eSec G))) (j : L.ι)
    (h : ⊤ ≤ (𝟙 (Sp ℂ) : Sp ℂ ⟶ _) ⁻¹ᵁ ((L.pull φ).pull (eSec G')).U (fun _ _ => j)) :
    valAt' (𝟙 (Sp ℂ)) _ ((rigPullOf φ y he L r).s fun _ _ => j).val =
      valAt' y ((L.pull (eSec G)).U fun _ => j) (r.s fun _ => j).val := by sorry
