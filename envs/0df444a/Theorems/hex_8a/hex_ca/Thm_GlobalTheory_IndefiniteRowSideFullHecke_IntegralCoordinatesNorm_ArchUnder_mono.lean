-- Prove2me | Theorems.hex_8a.hex_ca.Thm_GlobalTheory_IndefiniteRowSideFullHecke_IntegralCoordinatesNorm_ArchUnder_mono
-- name    : GlobalTheory.IndefiniteRowSideFullHecke.IntegralCoordinatesNorm.ArchUnder.mono
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T14:48:51.061273+00:00
-- url     : https://prove2.me/theorems/8aca91a7-8538-52d1-bef6-b2aa6a748ada
-- title:
--   Arch Under: mono
-- statement:
--   The Arch Under construction uses the mono property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/TorsionBlocks/IntegralCoordinatesNorm.lean#L93-L95
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/TorsionBlocks/IntegralCoordinatesNorm.lean#L93-L95

import Mathlib
import Definitions.hex_bc.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NormSumPairRankZeroOfCurveCoordNorm
import Definitions.hex_cf.hex_93.Def_Formalism_LocalToGlobal_IndefiniteForms_IndefiniteTree_RealCubicMeans_LeafBounds_IntegralLeaf_LeafINTFree
import Definitions.hex_34.hex_b9.Def_Formalism_LocalToGlobal_IndefiniteForms_IndefiniteTree_RealCubicMeans_LeafBounds_ArchimedeanLeaf_LeafARCHFree
import Definitions.hex_e2.hex_50.Def_Development_AbelianVarietyTheory_BlockTheory_TorsionBlocks_IntegralCoordinatesNorm
import Theorems.hex_cf.hex_a4.Thm_Formalism_BasicNotions_Loc_GoodCoef_mono
import Theorems.hex_b7.hex_80.Thm_Formalism_MainNotions_GL3Theta_TwistedThetaTheorem_mono

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.TaylorLogMetric Formalism.MainNotions.StandardLatticesGL3 GlobalTheory.NormSum
open Formalism.L2.Indef.Tree.ArchimedeanLeafBounds.Cuts (NonArchimedeanDefectBound ArchimedeanHeightBound)
open GlobalTheory GlobalTheory.IndefiniteRowSideFullHecke GlobalTheory.IndefiniteRowSideFullHecke.IntegralCoordinatesNorm

theorem GlobalTheory.IndefiniteRowSideFullHecke.IntegralCoordinatesNorm.ArchUnder.mono {H H' : D7 → Prop} (hH : ∀ D, H' D → H D) (h : ArchUnder H) : ArchUnder H' := by sorry
