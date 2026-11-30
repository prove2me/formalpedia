-- Prove2me | Theorems.hex_4f.hex_cc.Thm_WeightedBlowupChartPointUnits_Cb_etale_weighted_blowup_exceptional_chart_torsor_of_equivalence_gX_surj
-- name    : WeightedBlowupChartPointUnits.Cb.etale_weighted_blowup_exceptional_chart_torsor_of_equivalence.gX_surj
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T20:07:54.397375+00:00
-- url     : https://prove2.me/theorems/4fcc321a-6dff-51d1-8d54-77760d3494aa
-- title:
--   etale weighted blowup exceptional chart torsor of equivalence: g X surj
-- statement:
--   The etale weighted blowup exceptional chart torsor of equivalence construction uses the g X surj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/KummerExtensions/EtaleWeightedBlowupExceptionalChartTorsorOfEquiv.lean#L515-L572
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/KummerExtensions/EtaleWeightedBlowupExceptionalChartTorsorOfEquiv.lean#L515-L572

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

theorem WeightedBlowupChartPointUnits.Cb.etale_weighted_blowup_exceptional_chart_torsor_of_equivalence.gX_surj (I : Ideal (MvPolynomial (Fin d) R)) (hI : Ideal.span (Set.range MvPolynomial.X) = I)
    (n : ℕ) (T : Scheme.{0}ᵒᵖ) (y : Fin (n + 1) → (yoneda.obj (Uo d R I ⨯ Gm)).obj T)
    (z : (yoneda.obj (Uo d R I)).obj T) (hy : ∀ i, (yoneda.map (gmU d R I)).app T (y i) = z) :
    ∃ x : ((Xs d R).obj (op (SimplexCategory.mk n))).obj T,
      ∀ i, (gX I hI).app T (((Xs d R).map (vtx n i).op).app T x) = y i := by sorry
