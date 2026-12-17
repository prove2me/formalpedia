-- Prove2me | Theorems.hex_99.hex_68.Thm_GlobalTheory_LineQuot_map_biproduct_ext
-- name    : GlobalTheory.LineQuot.map_biproduct_ext
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T12:19:54.060747+00:00
-- url     : https://prove2.me/theorems/9968bda1-4085-53da-84ba-e5a2e5bf1eea
-- title:
--   Line Quot: map biproduct ext
-- statement:
--   The Line Quot construction uses the map biproduct ext property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsFlagBundleProjVectorBundle.lean#L106-L113
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsFlagBundleProjVectorBundle.lean#L106-L113

import Mathlib
import Definitions.hex_ed.hex_01.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CmpNaturality
import Definitions.hex_d4.hex_74.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsIsFlagBundleRankOne
import Definitions.hex_f2.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_JointlyEpiSectionsGenerateStatement
import Definitions.hex_f7.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GeneratingSectionsProjectiveMapStatement
import Definitions.hex_62.hex_66.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ProjectiveMapUniqueOfRelationStatement
import Definitions.hex_60.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ProjectiveRelationPullbackStatement
import Definitions.hex_40.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ProjectiveRelationUniqueQuotientStatement
import Definitions.hex_a2.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ProjectiveMapUniversalLineStatement
import Definitions.hex_46.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_VanishingLocusClosedSubschemeStatement
import Definitions.hex_18.hex_78.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFlagBundleProjVectorBundle
import Theorems.hex_58.hex_6b.Thm_Formalism_L2_Pj_FrCov_Rl_map
import Theorems.hex_f6.hex_ff.Thm_GlobalTheory_DiffVanish_map
import Theorems.hex_5c.hex_ce.Thm_GlobalTheory_FormalIsogeny_FiniteReduction_map
import Theorems.hex_46.hex_48.Thm_GlobalTheory_IsBicharacter_map
import Theorems.hex_4e.hex_b3.Thm_GlobalTheory_PowerPullback_backward
import Theorems.hex_37.hex_64.Thm_GlobalTheory_SegreCoord_RankOne_map
import Theorems.hex_60.hex_32.Thm_GlobalTheory_Specialise_Specializes_map
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_21.hex_62.Thm_GlobalTheory_VMetric_IsCInf_map
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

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
noncomputable section
open CategoryTheory Limits AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory GlobalTheory.VB GlobalTheory.LineQuot
open GlobalTheory GlobalTheory.LineQuot

theorem GlobalTheory.LineQuot.map_biproduct_ext {C D : Type*} [Category C] [Category D] [Preadditive C] [Preadditive D] (Φ : C ⥤ D)
    [Φ.Additive] {ι : Type} [Fintype ι] (f : ι → C) [HasBiproduct f] {Z : D} {a b : Φ.obj (⨁ f) ⟶ Z}
    (h : ∀ j, Φ.map (biproduct.ι f j) ≫ a = Φ.map (biproduct.ι f j) ≫ b) : a = b := by sorry
