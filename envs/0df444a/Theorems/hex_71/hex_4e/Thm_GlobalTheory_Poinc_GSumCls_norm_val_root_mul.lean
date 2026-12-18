-- Prove2me | Theorems.hex_71.hex_4e.Thm_GlobalTheory_Poinc_GSumCls_norm_val_root_mul
-- name    : GlobalTheory.Poinc.GSumCls.norm_val_root_mul
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-18T03:20:52.819283+00:00
-- url     : https://prove2.me/theorems/714e7d98-f4a5-52a2-9580-e7cf868e6000
-- title:
--   GSum Cls: norm val root mul
-- statement:
--   The GSum Cls construction uses the norm val root mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DeeperLevelValuesEqClassSumsPrescribedNorms.lean#L33-L47
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DeeperLevelValuesEqClassSumsPrescribedNorms.lean#L33-L47

import Mathlib
import Definitions.hex_b3.hex_16.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WtChar
import Definitions.hex_cf.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GalLab
import Definitions.hex_14.hex_53.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsGenLab
import Definitions.hex_9a.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaWeightPartValueDependsTraitLabelsClassStatement
import Definitions.hex_fb.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeightPartLeastVectorNormLeExpStatement
import Definitions.hex_d9.hex_51.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeightPartUniqueLeastVectorAttainsExpStatement
import Definitions.hex_62.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LatticeClassSumsOfTermsPrescribedNormsStatement
import Definitions.hex_d5.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeightPartsOverDividingThetaConstantIntegralStatement
import Definitions.hex_0d.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LabelsLift
import Definitions.hex_ea.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_QuadNonnegOfInt
import Definitions.hex_1f.hex_09.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IdlAlongNeTopOfValOn
import Definitions.hex_96.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DeeperLevelValuesEqClassSumsPrescribedNorms
import Theorems.hex_7d.hex_7c.Thm_GlobalTheory_ZH_PowSec_Reg_val
import Theorems.hex_10.hex_a4.Thm_ReciprocityTheory_L2DbarEstimates_Y_hy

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
attribute [local instance] Over.cartesianMonoidalCategory
noncomputable section
open GlobalTheory GlobalTheory.Poinc GlobalTheory.Poinc.GSumCls

theorem GlobalTheory.Poinc.GSumCls.norm_val_root_mul {o Ω : Type} [CommRing o] [Field Ω] [Algebra o Ω] {M : RatModel o Ω} (hM : ReciprocityTheory.ChartRestriction.G.Geo.Tor.IsNormalScheme M.Z)
    {p : ℕ} [Fact p.Prime] {y : Sp (OO p) ⟶ M.Z} {z : M.Z} (hy : y (cPt p) = z) {u x : Ω} {k : ℕ} (hk : 0 < k)
    (hu : u ^ k = 1) (hx : x ∈ M.O z) : ‖M.val (gPt p ≫ y) (u * x)‖ = ‖M.val (gPt p ≫ y) x‖ := by sorry
