-- Prove2me | Theorems.hex_6c.hex_2b.Thm_P2M_GlobalTheory_TChart_PeriodAdd_val____add_12392cedff33
-- name    : P2M_GlobalTheory_TChart_PeriodAdd_val____add_12392cedff33
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T21:33:25.246438+00:00
-- url     : https://prove2.me/theorems/6c2b09a8-9356-5bc1-abb1-55b5a6ceb834
-- title:
--   P2 M Global Theory TChart Period Add val    add 12392cedff33: P2 M Global Theory TChart Period Add val    add 12392cedff33
-- statement:
--   The P2 M Global Theory TChart Period Add val    add 12392cedff33 construction uses the P2 M Global Theory TChart Period Add val    add 12392cedff33 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PulledBackPeriodConstantsMultiplicative.lean#L170-L183
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PulledBackPeriodConstantsMultiplicative.lean#L170-L183

import Mathlib
import Definitions.hex_69.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PeriodRel
import Definitions.hex_0a.hex_66.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MumfordBundleIsoNormalisedRespectsLaws
import Definitions.hex_a7.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RefinesPolarisedDataBaseChangeSymmetric
import Definitions.hex_be.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_IsAbelianSchemeOfIsGrpPullback
import Definitions.hex_16.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PulledBackPeriodConstantsMultiplicative
import Theorems.hex_5e.hex_99.Thm_GlobalTheory_EndCalc_Rep_cub
import Theorems.hex_f4.hex_63.Thm_GlobalTheory_EvenTriv_Compat_cub
import Theorems.hex_7d.hex_7c.Thm_GlobalTheory_ZH_PowSec_Reg_val
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.ZM GlobalTheory.SiegelTor GlobalTheory.TorRef GlobalTheory.PolDeg GlobalTheory.SiegJoin GlobalTheory.TChart
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.LamRigid GlobalTheory.LamBiext
noncomputable section
open GlobalTheory GlobalTheory.TChart GlobalTheory.TChart.PeriodAdd

theorem P2M_GlobalTheory_TChart_PeriodAdd_val____add_12392cedff33 {o W : Type} [CommRing o] [CommRing W] [IsLocalRing W] (T : TautBase o W) (Z : Over (Sp W))
    {z : Z.left} {J : (Z.left ⟶ T.B.left) → T.M.L.ι} (hJ : Good T.M.L z J) (a a' b : Fin T.r → ℤ) :
    val (T.τ₀ (a + a') b) (toUnit Z).left z J *
        cubV T.cub z J (toUnit Z ≫ T.c₀ a) (toUnit Z ≫ T.c₀ a') (toUnit Z ≫ T.c₀ b) =
      val (T.τ₀ a b) (toUnit Z).left z J * val (T.τ₀ a' b) (toUnit Z).left z J := by sorry

alias «GlobalTheory».«TChart».«PeriodAdd».«val_τ₀_add» := P2M_GlobalTheory_TChart_PeriodAdd_val____add_12392cedff33
