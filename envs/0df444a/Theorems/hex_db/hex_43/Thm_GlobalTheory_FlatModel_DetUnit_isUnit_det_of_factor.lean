-- Prove2me | Theorems.hex_db.hex_43.Thm_GlobalTheory_FlatModel_DetUnit_isUnit_det_of_factor
-- name    : GlobalTheory.FlatModel.DetUnit.isUnit_det_of_factor
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T23:21:02.917292+00:00
-- url     : https://prove2.me/theorems/db43c827-2ce6-54c6-900d-251beb992594
-- title:
--   Det Unit: is Unit det of factor
-- statement:
--   The Det Unit construction uses the is Unit det of factor property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IntegralModelEmbeddingSecond.lean#L25-L35
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IntegralModelEmbeddingSecond.lean#L25-L35

import Mathlib
import Definitions.hex_ae.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MapPairDetCovec
import Definitions.hex_d6.hex_59.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SecValAt
import Definitions.hex_04.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegralModelEmbeddingFirstStatement
import Definitions.hex_45.hex_40.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_GrNormPosOfBasis
import Definitions.hex_47.hex_03.Def_Formalism_LocalToGlobal_ProjectiveLattices_SatLeaves
import Definitions.hex_3b.hex_98.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ChartFlagBaseHolds
import Definitions.hex_78.hex_68.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TangentFrameBaseChange
import Definitions.hex_7d.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OverInclusionBaseChangeModelStatement
import Definitions.hex_35.hex_df.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegralPointModelOverDvrStatement
import Definitions.hex_10.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegralModelEmbeddingSecond
import Theorems.hex_24.hex_a2.Thm_GlobalTheory_AdicCompl_isAdicComplete
import Theorems.hex_8b.hex_10.Thm_GlobalTheory_IndefiniteRowSideFullHecke_EpsilonPairingZeta_IsIntegers_isAdicComplete
import Theorems.hex_fe.hex_fb.Thm_GlobalTheory_LocalQuad_HermClass_Congr_det
import Theorems.hex_d5.hex_1f.Thm_GlobalTheory_PadicComplexHost_isAdicComplete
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
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open NumberField IsDedekindDomain
open scoped CategoryTheory.Obj CategoryTheory.MonObj TensorProduct NNReal
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Pdiv ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD
open Formalism.L2.Pj GlobalTheory.HTLat GlobalTheory.HTLat.OmegaRank GlobalTheory.AllWt GlobalTheory.FlatLine GlobalTheory.CompHt GlobalTheory.FlatCore GlobalTheory.LineNorm
attribute [local instance] Over.cartesianMonoidalCategory
attribute [local instance] algPadicInt algPadicField towerPadic factPadic GlobalTheory.PadicComplexHost.isAdicComplete
open GlobalTheory.FlatModel
open GlobalTheory GlobalTheory.FlatModel GlobalTheory.FlatModel.DetUnit

theorem GlobalTheory.FlatModel.DetUnit.isUnit_det_of_factor {R : Type} [CommRing R] {m g : ℕ} (h U : Fin m → Fin g → R)
    (M : Matrix (Fin m) (Fin m) R) (C : Fin m → Fin g → R) (hU : ∀ k b, U k b = ∑ j, M k j * C j b)
    (hP : IsUnit (pairDet h U)) : IsUnit M.det := by sorry
