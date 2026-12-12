-- Prove2me | Theorems.hex_86.hex_02.Thm_GlobalTheory_HalfRatio_prod_tau
-- name    : GlobalTheory.HalfRatio.prod_tau
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-12T12:55:37.96406+00:00
-- url     : https://prove2.me/theorems/8602b550-8ad8-56ab-9152-1df6222ef311
-- title:
--   Half Ratio: prod tau
-- statement:
--   The Half Ratio construction uses the prod tau property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsFractionConstantPeriodRatioPolarised.lean#L86-L93
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsFractionConstantPeriodRatioPolarised.lean#L86-L93

import Mathlib
import Definitions.hex_ce.hex_b2.Def_Development_AbelianVarietyTheory_Definitions_Divisors_EvenDefect
import Definitions.hex_92.hex_b7.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__SiegelToroidalPolCharts_b3217ed998ffde8d
import Definitions.hex_87.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_SecCmp
import Definitions.hex_28.hex_81.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFractionConstantPeriodRatioPolarised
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
open GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.ZM GlobalTheory.SiegelTor GlobalTheory.TorRef GlobalTheory.PolDeg
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
noncomputable section
open GlobalTheory GlobalTheory.HalfRatio

theorem GlobalTheory.HalfRatio.prod_tau {R : Type} [CommRing R] [IsDomain R] (D : DegPre R) (a b : D.X) {U : Type} [CommGroup U]
    (h : ((TK R).left ⟶ D.P.A.left) → U) :
    ∏ k : ((PUnit ⊕ PUnit) ⊕ PUnit) ⊕ PUnit, h (𝟙 _ ≫ Sum.elim (Sum.elim (Sum.elim (fun _ => ptK (D.c (a + b))) fun _ => ptK (D.c a))
        fun _ => ptK (D.c b)) (fun _ => (toUnit (TK R)).left ≫ eSec D.P.A) k) ^
      (Sum.elim (Sum.elim (Sum.elim (fun _ => -1) fun _ => - -1) fun _ => - -1) (fun _ => -1) k : ℤ) =
      (h (ptK (D.c (a + b))))⁻¹ * h (ptK (D.c a)) * h (ptK (D.c b)) * (h ((toUnit (TK R)).left ≫ eSec D.P.A))⁻¹ := by sorry
