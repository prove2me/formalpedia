-- Prove2me | Theorems.hex_52.hex_f6.Thm_WeightedBlowupChartPointUnits_Cb_etale_weighted_blowup_exceptional_chart_torsor_of_equivalence_liftOpen_comp
-- name    : WeightedBlowupChartPointUnits.Cb.etale_weighted_blowup_exceptional_chart_torsor_of_equivalence.liftOpen_comp
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T20:08:36.716257+00:00
-- url     : https://prove2.me/theorems/52f6c35e-c459-4c97-886c-94bf7026885d
-- title:
--   etale weighted blowup exceptional chart torsor of equivalence: lift Open comp
-- statement:
--   The etale weighted blowup exceptional chart torsor of equivalence construction uses the lift Open comp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/KummerExtensions/EtaleWeightedBlowupExceptionalChartTorsorOfEquiv.lean#L195-L198
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/KummerExtensions/EtaleWeightedBlowupExceptionalChartTorsorOfEquiv.lean#L195-L198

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

theorem WeightedBlowupChartPointUnits.Cb.etale_weighted_blowup_exceptional_chart_torsor_of_equivalence.liftOpen_comp {E : Spc} {S : Scheme.{0}} (V : S.Opens) (f : E ⟶ sch.obj S) (h) :
    liftOpen V f h ≫ sch.map V.ι = f := by sorry
