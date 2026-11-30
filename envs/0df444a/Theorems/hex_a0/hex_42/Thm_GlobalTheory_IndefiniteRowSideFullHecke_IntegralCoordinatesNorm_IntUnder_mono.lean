-- Prove2me | Theorems.hex_a0.hex_42.Thm_GlobalTheory_IndefiniteRowSideFullHecke_IntegralCoordinatesNorm_IntUnder_mono
-- name    : GlobalTheory.IndefiniteRowSideFullHecke.IntegralCoordinatesNorm.IntUnder.mono
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T14:59:50.56112+00:00
-- url     : https://prove2.me/theorems/a0424ea7-27df-485c-9009-dba9ea31805a
-- title:
--   Int Under: mono
-- statement:
--   The Int Under construction uses the mono property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/TorsionBlocks/IntegralCoordinatesNorm.lean#L84-L91
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/TorsionBlocks/IntegralCoordinatesNorm.lean#L84-L91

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

theorem GlobalTheory.IndefiniteRowSideFullHecke.IntegralCoordinatesNorm.IntUnder.mono {H H' : D7 → Prop} {A A' : ∀ D : D7, Set (Ideal (𝓞 D.host.K))} (hH : ∀ D, H' D → H D)
    (hA : ∀ D, A' D ⊆ A D) (h : IntUnder H A) : IntUnder H' A' := by sorry
