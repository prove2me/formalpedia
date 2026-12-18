-- Prove2me | Theorems.hex_65.hex_26.Thm_GlobalTheory_Poinc_GApprox_exists_hasSupports_int
-- name    : GlobalTheory.Poinc.GApprox.exists_hasSupports_int
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-18T04:17:49.21252+00:00
-- url     : https://prove2.me/theorems/65267de1-800a-5edf-a4c7-7df465e6f5f7
-- title:
--   GApprox: exists has Supports int
-- statement:
--   The GApprox construction uses the exists has Supports int property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsApproxPoincareSeriesAtThetaSetupPoints.lean#L76-L81
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsApproxPoincareSeriesAtThetaSetupPoints.lean#L76-L81

import Mathlib
import Definitions.hex_6e.hex_e4.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ThetaSetupStructureMapComp
import Definitions.hex_cd.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CongModOfSpan
import Definitions.hex_0a.hex_56.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ClassicalTraitsFourierTermsAllLevelsStatement
import Definitions.hex_8f.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsClassicalTraitSystemAtClosedPointStatement
import Definitions.hex_8b.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PosDefMapIntOfPos
import Definitions.hex_84.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCommonModule
import Definitions.hex_80.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SqLeOfForallNonneg
import Definitions.hex_be.hex_90.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsUniformStrictnessAndFaceCutBounds
import Definitions.hex_9e.hex_db.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_IsMaximalComapMaximalIdealOO
import Definitions.hex_52.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsApproxPoincareSeriesAtThetaSetupPoints
import Theorems.hex_5b.hex_cf.Thm_GlobalTheory_IsGradedMap_id
import Theorems.hex_48.hex_2f.Thm_GlobalTheory_SS_FrobLB_Fix_id
import Theorems.hex_0b.hex_a9.Thm_GlobalTheory_Serre_IsLinearPullback_id
import Theorems.hex_4c.hex_4a.Thm_GlobalTheory_ThetaAffineGlue_IsMap_id
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.AnForm.R
open GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.ZM GlobalTheory.SiegelTor GlobalTheory.ZH
open scoped CategoryTheory.Obj
open GlobalTheory.Poinc
noncomputable section
open GlobalTheory GlobalTheory.Poinc GlobalTheory.Poinc.GApprox

theorem GlobalTheory.Poinc.GApprox.exists_hasSupports_int (q : ℕ) (φ : InvFun ℤ) (hpol : IsPolFan id q φ) :
    ∃ d, 1 ≤ d ∧ HasSupports (id : ℤ → ℤ) q φ d := by sorry
