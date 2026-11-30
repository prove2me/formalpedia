-- Prove2me | Theorems.hex_d1.hex_5c.Thm_WeightedBlowupChartPointUnits_Cb_etale_weighted_blowup_exceptional_chart_torsor_of_equivalence_pb_mk
-- name    : WeightedBlowupChartPointUnits.Cb.etale_weighted_blowup_exceptional_chart_torsor_of_equivalence.pb_mk
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T20:08:06.06614+00:00
-- url     : https://prove2.me/theorems/d15c3f16-ca86-578e-86a4-da93f1d3b9e1
-- title:
--   etale weighted blowup exceptional chart torsor of equivalence: pb mk
-- statement:
--   The etale weighted blowup exceptional chart torsor of equivalence construction uses the pb mk property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/KummerExtensions/EtaleWeightedBlowupExceptionalChartTorsorOfEquiv.lean#L367-L374
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/KummerExtensions/EtaleWeightedBlowupExceptionalChartTorsorOfEquiv.lean#L367-L374

import Mathlib
import Definitions.hex_2a.hex_fb.Def_Development_EtaleCohomology_CohomologicalPurity_LeafWEqvLPf
import Definitions.hex_56.hex_53.Def_Development_EtaleCohomology_CohomologicalPurity_LeafWCechRec
import Definitions.hex_15.hex_86.Def_Development_EtaleCohomology_KummerExtensions_EtaleWeightedBlowupExceptionalChartTorsorOfEquiv
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC
open LateralTheory.CohomologicalPurity LateralTheory.CohomologicalPurity.Thom LateralTheory.CohomologicalPurity.Thom.ExcP.Chart
open WeightedBlowupChartPointUnits WeightedBlowupChartPointUnits.Cb WeightedBlowupChartPointUnits.Cb.etale_weighted_blowup_exceptional_chart_torsor_of_equivalence
variable {d : ℕ} {R : Type} [CommRing R]

theorem WeightedBlowupChartPointUnits.Cb.etale_weighted_blowup_exceptional_chart_torsor_of_equivalence.pb_mk {A B C : Spc} (f : A ⟶ C) (g : B ⟶ C) {n : SimplexCategoryᵒᵖ} {T : Scheme.{0}ᵒᵖ}
    (a : (A.obj n).obj T) (b : (B.obj n).obj T) (h : (f.app n).app T a = (g.app n).app T b) :
    ∃ x : ((pullback f g).obj n).obj T, ((pullback.fst f g).app n).app T x = a ∧
      ((pullback.snd f g).app n).app T x = b := by sorry
