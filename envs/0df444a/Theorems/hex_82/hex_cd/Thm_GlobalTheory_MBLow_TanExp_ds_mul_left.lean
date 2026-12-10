-- Prove2me | Theorems.hex_82.hex_cd.Thm_GlobalTheory_MBLow_TanExp_ds_mul_left
-- name    : GlobalTheory.MBLow.TanExp.ds_mul_left
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-10T11:17:52.854308+00:00
-- url     : https://prove2.me/theorems/82cdb0dc-9158-59e1-bf00-f3a29d640459
-- title:
--   Tan Exp: ds mul left
-- statement:
--   The Tan Exp construction uses the ds mul left property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TangentVectorSectionValueEqExpansionSum.lean#L79-L86
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TangentVectorSectionValueEqExpansionSum.lean#L79-L86

import Definitions.hex_df.hex_87.Def_Development_AbelianVarietyTheory_Definitions_Divisors_TanRel
import Definitions.hex_42.hex_89.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsPolAVSectionInverseImage
import Definitions.hex_86.hex_7b.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__AbsoluteSiegel_820f6195fb592ab8
import Definitions.hex_06.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoeffTopMonEqZero
import Definitions.hex_b6.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TangentVectorLiftsToDegenerationPoint
import Definitions.hex_a7.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RigValD
import Definitions.hex_a1.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ModelTangentVectorTorusPointReducesToOriginStatement
import Definitions.hex_fc.hex_77.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegralSectionValueTangentEqAdicExpansionSumStatement
import Definitions.hex_5b.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HasSumDualNumberCoordsOfAdicSumStatement
import Definitions.hex_33.hex_97.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FirstJetTermsGaugeUnitMulBaseChangeStatement
import Definitions.hex_0f.hex_77.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SectionValueGenericTangentEqUnitMulCombinationStatement
import Definitions.hex_01.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TangentVectorSectionValueEqExpansionSum
import Theorems.hex_66.hex_23.Thm_Formalism_L2_Host_ActsAs_snd

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField MeasureTheory
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.GeometryOfNumbersTheory
open GlobalTheory GlobalTheory.LieHt GlobalTheory.Cartier GlobalTheory.ThetaOnto GlobalTheory.MBModel GlobalTheory.KeyCl GlobalTheory.Ex GlobalTheory.MBLow GlobalTheory.SecJet
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
noncomputable section
open GlobalTheory GlobalTheory.MBLow GlobalTheory.MBLow.TanExp
variable {K : Type} [Field K]
variable {Ix : Type}

theorem GlobalTheory.MBLow.TanExp.ds_mul_left {f : Ix → DualNumber K} {s : DualNumber K} [TopologicalSpace K] [IsTopologicalRing K] (u : DualNumber K)
    (h : HasSum (fun a => (f a).fst) s.fst ∧ HasSum (fun a => (f a).snd) s.snd) :
    HasSum (fun a => (u * f a).fst) (u * s).fst ∧ HasSum (fun a => (u * f a).snd) (u * s).snd := by sorry
