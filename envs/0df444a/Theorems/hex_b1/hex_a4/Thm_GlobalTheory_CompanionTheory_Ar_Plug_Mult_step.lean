-- Prove2me | Theorems.hex_b1.hex_a4.Thm_GlobalTheory_CompanionTheory_Ar_Plug_Mult_step
-- name    : GlobalTheory.CompanionTheory.Ar.Plug.Mult.step
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T08:16:29.566557+00:00
-- url     : https://prove2.me/theorems/b1a442f3-5fca-5704-9667-e86b501f9355
-- title:
--   Mult: step
-- statement:
--   The Mult construction uses the step property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/StrictWeightGrowthBound.lean#L197-L237
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/StrictWeightGrowthBound.lean#L197-L237

import Mathlib
import Definitions.hex_63.hex_41.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_ModelSmall
import Definitions.hex_34.hex_d0.Def_Development_AutomorphicSpectrum_Statements_TowerExistence_GoodTowerExistsX
import Definitions.hex_cb.hex_cb.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_VolumeInputs
import Definitions.hex_4e.hex_0f.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_OverLaUnique
import Definitions.hex_b4.hex_ee.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterNamed
import Definitions.hex_23.hex_f7.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterSt
import Definitions.hex_fa.hex_08.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_SumFundCoMulSumIic
import Definitions.hex_ac.hex_de.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_ExistsFormDefiningValueStatement
import Definitions.hex_99.hex_83.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_GoodOriginRootWeightBoundStatement
import Definitions.hex_08.hex_81.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_StrictWeightGrowthBound
import Theorems.hex_0f.hex_8f.Thm_GlobalTheory_CompHt_LieTie_scale
import Theorems.hex_9b.hex_a3.Thm_GlobalTheory_CubeLift_Cub_step
import Theorems.hex_f6.hex_8c.Thm_GlobalTheory_CubeLift_Reduces_scale
import Theorems.hex_fe.hex_78.Thm_GlobalTheory_GenericFreeness_QuotientsFreeAway_step
import Theorems.hex_98.hex_ed.Thm_GlobalTheory_IndefiniteRowSideFullHecke_FockOrthogonalDecomposition_KfinTied_some
import Theorems.hex_e3.hex_59.Thm_GlobalTheory_MulSplit_Descends_weight
import Theorems.hex_ea.hex_24.Thm_GlobalTheory_PolSpread_Spreads_step
import Theorems.hex_a1.hex_d4.Thm_GlobalTheory_RigidGeneric_Pulls_scale
import Theorems.hex_ad.hex_0d.Thm_GlobalTheory_SS_Slope_step
import Theorems.hex_e4.hex_94.Thm_GlobalTheory_SerreTorsion_step
import Theorems.hex_7e.hex_59.Thm_GlobalTheory_ShortSpanCompare_ValueLaw_scale
import Theorems.hex_65.hex_09.Thm_GlobalTheory_SimLift_step
import Theorems.hex_29.hex_9f.Thm_GlobalTheory_ZM_Coord_scale
import Theorems.hex_b1.hex_c7.Thm_GlobalTheory_ZM_SegreCoord_scale

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Filter Topology
open Formalism.L2.Pj ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD Formalism.BasicNotions Formalism.MainNotions
open GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Rec GlobalTheory.CompanionTheory.Ar.Plug
attribute [-instance] GlobalTheory.CompHt.fintypePsi
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Plug GlobalTheory.CompanionTheory.Ar.Plug.Mult
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E} {Dw : Datum H}
  {l : Level H} {Xo : Moduli Dw l} {c : Coeff l} {O : Type} [CommRing O] {β : O →+* c.F} {Y : Model Xo c β}
  {S : Finset ℕ} {RM : Top.RootModel (CMType H) (Dw.p + Dw.q)}
  {Sys : PB.AnSys (Top.dimFl (CMType H) (Dw.p + Dw.q)) (Option (RootIx Dw))} {Fx : FixedData Y Sys}

theorem GlobalTheory.CompanionTheory.Ar.Plug.Mult.step (Or : RootOrigin Y S RM Fx) (u : GlobalTheory.AllWt.Weight Dw) (nu : Top.Wt (CMType H) (Dw.p + Dw.q))
    {q₀ : ℕ} (hq₀ : 0 < q₀) {n₀ : Option (RootIx Dw) → ℤ} {ε : RM.Ω}
    (hεm : ε ∈ chartLatNm RM.y (Top.combLine (RM.line 1) n₀).a 1) {w e : MRing RM.ι}
    (hform : Small.IsFormOff (mCoordIdeal RM.y) (w * e))
    (hev : ∀ z : (Σ k, RM.ι k) → ℂ, MvPolynomial.aeval z e ≠ 0 →
      ∃ x, Small.HasVal RM.y (Top.combLine (RM.line 1) n₀).a ε z x)
    {C s t : ℝ} (q : ℕ) (hq : (q : ℝ) * s = 8 * q₀) (m : Option (RootIx Dw) → ℤ)
    (hmZ : ∀ j, m j = q * nOf u j - 8 * n₀ j)
    (hmR : ∀ j, (m j : ℝ) = q * RM.coef (reW u - s • nu) s j)
    (hI : ∀ z ∈ mcPts (mCoordIdeal RM.y), MvPolynomial.aeval z w ≠ 0 → ∀ x : ℂ,
      Small.HasVal RM.y (Top.combLine (RM.line 1) n₀).a ε z x → x ≠ 0 →
        s / q₀ * Real.log ‖x‖ + RM.weight (Top.scale s) (reW u - s • nu) s z ≤
          C * s + Real.log (∏ r, (Or.sing r).h z ^ nOf u (some r)))
    (τ : ℕ) (σ : RM.Ω) (hσ : σ ∈ chartLatNm RM.y (Top.combLine (RM.line (Top.scale s)) m).a τ)
    (hS : IsSmallH (mCoordIdeal RM.y) RM.y (Small.shiftH (Top.combLine (RM.line (Top.scale s)) m) (q * t)) τ σ) :
    σ * (ε ^ 8) ^ τ ∈ modelSmall Or ((τ * q) • u) (Real.exp (((τ * q : ℕ) : ℝ) * (t + C * s))) := by sorry
