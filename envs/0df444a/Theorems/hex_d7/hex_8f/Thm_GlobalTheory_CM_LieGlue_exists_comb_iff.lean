-- Prove2me | Theorems.hex_d7.hex_8f.Thm_GlobalTheory_CM_LieGlue_exists_comb_iff
-- name    : GlobalTheory.CM.LieGlue.exists_comb_iff
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T13:16:28.301802+00:00
-- url     : https://prove2.me/theorems/d78f59e1-0354-5355-97aa-916bb88e06c2
-- title:
--   Lie Glue: exists comb iff
-- statement:
--   The Lie Glue construction uses the exists comb iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CubicalLineBundles/LieLatticeLocalBasisDescription.lean#L135-L156
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CubicalLineBundles/LieLatticeLocalBasisDescription.lean#L135-L156

import Mathlib
import Definitions.hex_18.hex_26.Def_Development_AbelianVarietyTheory_Definitions_CMLattices_ExistsIsThetaDegOfIsLocalModel
import Definitions.hex_ad.hex_15.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_CmCurveBaseChangeComp
import Definitions.hex_9b.hex_10.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_SemiAbelianHomExtensionUnique
import Definitions.hex_09.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_LieCombBaseChange
import Definitions.hex_d5.hex_07.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_IsLieBasisIffIsUnitDet
import Definitions.hex_4b.hex_87.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsIsLieBasisBaseChange
import Definitions.hex_e5.hex_30.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_UnivChartOfStandardSmooth
import Definitions.hex_be.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_IsAbelianSchemeOfIsGrpPullback
import Definitions.hex_75.hex_13.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_LieLatticeLocalBasisDescription
import Theorems.hex_50.hex_22.Thm_GlobalTheory_DedekindExt_Agree_comp
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.GeometryOfNumbersTheory
open scoped CategoryTheory.Obj
open GlobalTheory GlobalTheory.CM
noncomputable section
open GlobalTheory GlobalTheory.CM GlobalTheory.CM.LieGlue

theorem GlobalTheory.CM.LieGlue.exists_comb_iff {R K : Type} [CommRing R] [Field K] [Algebra R K] (r : R) (g : Localization.Away r →+* K)
    (hg : g.comp (algebraMap R _) = algebraMap R K) {n : ℕ} (M : Matrix (Fin n) (Fin n) K) (c : Fin n → K) :
    (∃ a : Fin n → Localization.Away r, c = ∑ j, g (a j) • M j) ↔
      ∃ (k : ℕ) (a : Fin n → R), r ^ k • c = ∑ j, a j • M j := by sorry
