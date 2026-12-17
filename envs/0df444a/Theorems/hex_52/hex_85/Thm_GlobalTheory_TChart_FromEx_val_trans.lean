-- Prove2me | Theorems.hex_52.hex_85.Thm_GlobalTheory_TChart_FromEx_val_trans
-- name    : GlobalTheory.TChart.FromEx.val_trans
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T03:37:05.653112+00:00
-- url     : https://prove2.me/theorems/5285b8ee-02e6-59b9-9387-3bce52ce73fd
-- title:
--   From Ex: val trans
-- statement:
--   The From Ex construction uses the val trans property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsDataFrom.lean#L313-L361
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsDataFrom.lean#L313-L361

import Mathlib
import Definitions.hex_ea.hex_40.Def_Development_AbelianVarietyTheory_Definitions_Divisors_GalRigidOfSurjective
import Definitions.hex_7c.hex_97.Def_Development_AbelianVarietyTheory_Definitions_Divisors_MinSt5OfMinSt4
import Definitions.hex_5f.hex_d4.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsChartMember
import Definitions.hex_d9.hex_08.Def_Development_AbelianVarietyTheory_Definitions_Divisors_TateProductRigidificationTrivial
import Definitions.hex_38.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TautBaseChangeTripleLiftLeft
import Definitions.hex_a7.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RefinesPolarisedDataBaseChangeSymmetric
import Definitions.hex_38.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsDataFrom
import Theorems.hex_3d.hex_69.Thm_GlobalTheory_LocLift_HasLifts_lift
import Theorems.hex_20.hex_3d.Thm_GlobalTheory_SqZero_IsAway_lift
import Theorems.hex_8d.hex_c3.Thm_GlobalTheory_TorsionIntegral_val_trans
import Theorems.hex_7d.hex_7c.Thm_GlobalTheory_ZH_PowSec_Reg_val

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.ZM GlobalTheory.SiegelTor GlobalTheory.TorRef GlobalTheory.PolDeg GlobalTheory.Poinc GlobalTheory.SiegJoin GlobalTheory.TChart
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.TChart GlobalTheory.TChart.FromEx
variable {o W V : Type} [CommRing o] [CommRing W] [IsLocalRing W] [CommRing V] [IsDomain V] (T : TautBase o W)
  (iw : W →+* V)

theorem GlobalTheory.TChart.FromEx.val_trans (x y : Fin T.r → ℤ) {z : (TK V).left} {J : ((TK V).left ⟶ T.B.left) → T.M.L.ι}
    {J' : ((TK V).left ⟶ (Bp T iw).left) → PUnit → T.M.L.ι} (hJ : Good T.M.L z J) (hJ' : Good (Mp T iw).L z J') :
    val (T.τ₀ x y) ((TK V).hom ≫ spMap iw) z (Jd T iw z J') =
      lamVal (wLam T iw) (lift (cK T iw x) (cK T iw y)).left z J J' * val (T.τ₀ x y) ((TK V).hom ≫ spMap iw) z J := by sorry
