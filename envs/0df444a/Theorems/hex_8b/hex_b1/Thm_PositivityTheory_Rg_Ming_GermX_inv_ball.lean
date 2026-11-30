-- Prove2me | Theorems.hex_8b.hex_b1.Thm_PositivityTheory_Rg_Ming_GermX_inv_ball
-- name    : PositivityTheory.Rg.Ming.GermX.inv_ball
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T15:01:27.077815+00:00
-- url     : https://prove2.me/theorems/8bb14f72-909c-401c-a2d2-87aafd707df7
-- title:
--   Germ X: inv ball
-- statement:
--   The Germ X construction uses the inv ball property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/PointAveraging/MinkowskiBalls/MeasurableSetBallM.lean#L272-L305
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/PointAveraging/MinkowskiBalls/MeasurableSetBallM.lean#L272-L305

import Definitions.hex_32.hex_e4.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_GermIntegrals_StepSt
import Definitions.hex_fb.hex_74.Def_Development_WeilBound_RepresentationTheoryGL_PointAveraging_MinkowskiBalls_MeasurableSetBallM
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.ThetaGL ValuativeRel PositivityTheory.Tls2.Ming3
open scoped Topology Pointwise
noncomputable section
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.Ming PositivityTheory.Rg.Ming.GermX
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
  [MeasurableSpace k] [BorelSpace k]

theorem PositivityTheory.Rg.Ming.GermX.inv_ball (hb : BallSt) {r t : ℕ} (μ : kˣ →* ℂˣ) {V W : Type} [AddCommGroup V] [Module ℂ V]
    [AddCommGroup W] [Module ℂ W] (σ : Representation ℂ (GL (Fin r) k) V)
    (π : Representation ℂ (GL (Fin (r + t)) k) W)
    (B : SB (Matrix (Fin (r + t)) (Fin r) k) →ₗ[ℂ] W →ₗ[ℂ] V) (hE : Equi μ σ π B) (w : W)
    (I : kˣ → Matrix (Fin (r + t)) (Fin r) k → SB (Matrix (Fin (r + t)) (Fin r) k))
    (hI : ∀ c x, (I c x).1 = (ballM c x).indicator (fun _ => (1 : ℂ)))
    {c : kˣ} (hc : valuation k (c : k) < 1)
    (hcS : ∀ h ∈ KO k (Fin (r + t)), h.val ∈ ballM c (1 : Matrix (Fin (r + t)) (Fin (r + t)) k) →
      h ∈ {h : GL (Fin (r + t)) k | π h w = w} ∩ {h | μ (Matrix.GeneralLinearGroup.det h) = 1})
    (c' : kˣ) (x : Matrix (Fin (r + t)) (Fin r) k) (hx : x ∈ ballM c (GlobalTheory.GodementJacquet.eMat k r t)) :
    B (I c' x) w = B (I c' (GlobalTheory.GodementJacquet.eMat k r t)) w := by sorry
