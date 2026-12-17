-- Prove2me | Theorems.hex_db.hex_52.Thm_GlobalTheory_FlatDenom_det_mul_eq_sum
-- name    : GlobalTheory.FlatDenom.det_mul_eq_sum
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T00:40:02.806931+00:00
-- url     : https://prove2.me/theorems/db52d6ff-35f8-5c08-a3f0-a0155a3afdb3
-- title:
--   Flat Denom: det mul eq sum
-- statement:
--   The Flat Denom construction uses the det mul eq sum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsFrPtOfClosedPoint.lean#L43-L51
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsFrPtOfClosedPoint.lean#L43-L51

import Mathlib
import Definitions.hex_fe.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsPreimmersionFst
import Definitions.hex_f0.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegralModelDomainOverInclusion
import Definitions.hex_6f.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegralPointModelOverDvr
import Definitions.hex_a0.hex_84.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TangentBasisMapCompatible
import Definitions.hex_2d.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EmbeddingSectionCompatibility
import Definitions.hex_cc.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsDvrOverHeightOne
import Definitions.hex_30.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PropertyOfCodimOneLocalUnits
import Definitions.hex_bf.hex_02.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLocalUnitOfDvrUnit
import Definitions.hex_71.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FormalGroupDeterminantPowDepthBasisChangeInvariaStatement
import Definitions.hex_99.hex_90.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_TanLinOfCombLinear
import Definitions.hex_62.hex_29.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_IntegralOfFrChg
import Definitions.hex_aa.hex_97.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DetMulExpandAlt
import Definitions.hex_96.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFrPtOfClosedPoint
import Theorems.hex_9f.hex_24.Thm_Formalism_MainNotions_G_ValuationFitting_det_mul_eq_sum
import Theorems.hex_5b.hex_cf.Thm_GlobalTheory_IsGradedMap_id
import Theorems.hex_fe.hex_fb.Thm_GlobalTheory_LocalQuad_HermClass_Congr_det
import Theorems.hex_cc.hex_19.Thm_GlobalTheory_LocalQuad_HermClass_Congr_submatrix
import Theorems.hex_48.hex_2f.Thm_GlobalTheory_SS_FrobLB_Fix_id
import Theorems.hex_0b.hex_a9.Thm_GlobalTheory_Serre_IsLinearPullback_id
import Theorems.hex_4c.hex_4a.Thm_GlobalTheory_ThetaAffineGlue_IsMap_id

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry NumberField IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD
open Formalism.L2.Pj GlobalTheory.AllWt GlobalTheory.FlatLine GlobalTheory.FlatCore GlobalTheory.LineNorm GlobalTheory.FlatModel
noncomputable section
open GlobalTheory GlobalTheory.FlatDenom

theorem GlobalTheory.FlatDenom.det_mul_eq_sum {V : Type} [CommRing V] {m g : ℕ} (M : Matrix (Fin m) (Fin g) V) (C : Matrix (Fin g) (Fin m) V) :
    (M * C).det = ∑ J : Fin m → Fin g, (∏ i, M i (J i)) * (C.submatrix J id).det := by sorry
