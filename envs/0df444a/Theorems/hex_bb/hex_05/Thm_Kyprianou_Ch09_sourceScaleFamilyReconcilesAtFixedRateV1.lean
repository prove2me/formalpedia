-- Prove2me | Theorems.hex_bb.hex_05.Thm_Kyprianou_Ch09_sourceScaleFamilyReconcilesAtFixedRateV1
-- name    : Kyprianou.Ch09.sourceScaleFamilyReconcilesAtFixedRateV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-05T19:19:22.868041+00:00
-- url     : https://prove2.me/theorems/bb052c89-b3eb-5cca-9bde-27f3e2144db7
-- title:
--   Reconcile the Chapter 9 scale witness with the Chapter 8 family at the chosen rate
-- statement:
--   The actual Chapter 8 scale family can be chosen with its prescribed Chapter 9 witness at the specified rate and is strictly positive at positive arguments for every nonnegative rate.
-- source:
--   Kyprianou (2006), Chapter 9, supporting lemma.

import Definitions.hex_7a.hex_3f.Def_Kyprianou_Ch09_SourceCore
import Definitions.hex_c8.hex_47.Def_Kyprianou_Ch08_StageCFoundation_B
import Theorems.hex_4a.hex_5b.Thm_Kyprianou_Ch08_StageB_source_result81_scale_exists_positive
import Theorems.hex_d7.hex_cb.Thm_Kyprianou_Ch09_sourceScaleEqChapterEightV1

open MeasureTheory ProbabilityTheory Kyprianou.Ch08 Kyprianou.Ch08.StageB
set_option autoImplicit false

/-- Extend the actual Chapter 9 witness at one rate to a compatible Chapter 8 family. -/

theorem Kyprianou.Ch09.sourceScaleFamilyReconcilesAtFixedRateV1 {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (D : SpectrallyNegativeModel Ω P)
    (ψ : ℝ → ℝ) (hψ : IsLaplaceExponent (SpectrallyNegativeModel.toData P D) ψ)
    (q : ℝ) (W : ℝ → ℝ) (hW : Kyprianou.Ch09.B1.IsScale ψ q W)
    (hDom : IsScaleTransformDomainBridge ψ q) :
    ∃ V : ℝ → ℝ → ℝ, HasSourceScaleFamily ψ V ∧ (V q = W) ∧
      ∀ r a : ℝ, 0 ≤ r → 0 < a → 0 < V r a := by sorry
