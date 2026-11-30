-- Prove2me | Theorems.hex_5a.hex_e1.Thm_WeightedBlowupChartPointUnits_Cb_etale_weighted_blowup_exceptional_chart_torsor_of_equivalence_gX_inj
-- name    : WeightedBlowupChartPointUnits.Cb.etale_weighted_blowup_exceptional_chart_torsor_of_equivalence.gX_inj
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T20:07:52.752126+00:00
-- url     : https://prove2.me/theorems/5ae1e2e5-5c2c-59e4-bf61-14ec04a621ca
-- title:
--   etale weighted blowup exceptional chart torsor of equivalence: g X inj
-- statement:
--   The etale weighted blowup exceptional chart torsor of equivalence construction uses the g X inj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/KummerExtensions/EtaleWeightedBlowupExceptionalChartTorsorOfEquiv.lean#L448-L489
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/KummerExtensions/EtaleWeightedBlowupExceptionalChartTorsorOfEquiv.lean#L448-L489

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

theorem WeightedBlowupChartPointUnits.Cb.etale_weighted_blowup_exceptional_chart_torsor_of_equivalence.gX_inj (hm : Mono (pr d R).hom) (I : Ideal (MvPolynomial (Fin d) R))
    (hI : Ideal.span (Set.range MvPolynomial.X) = I) (n : ℕ) (T : Scheme.{0}ᵒᵖ)
    (x x' : ((Xs d R).obj (op (SimplexCategory.mk n))).obj T)
    (h : ∀ i, (gX I hI).app T (((Xs d R).map (vtx n i).op).app T x) =
      (gX I hI).app T (((Xs d R).map (vtx n i).op).app T x')) : x = x' := by sorry
