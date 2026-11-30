-- Prove2me | Theorems.hex_85.hex_16.Thm_UpperTheory_Lit_Cusp_conv_assoc
-- name    : UpperTheory.Lit.Cusp.conv_assoc
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T08:13:04.434513+00:00
-- url     : https://prove2.me/theorems/85165071-522e-5ed4-a985-1d82bee0e379
-- title:
--   Cusp: conv assoc
-- statement:
--   The Cusp construction uses the conv assoc property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/ThetaCorrespondence/RealBands/ConvAssoc.lean#L7-L36
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/ThetaCorrespondence/RealBands/ConvAssoc.lean#L7-L36

import Mathlib
import Definitions.hex_87.hex_ab.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_RealBands_IsBand
import Definitions.hex_e3.hex_ee.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_RealBands_ConvAssoc
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Filter UpperTheory.Lit.Cusp
open scoped Topology

theorem UpperTheory.Lit.Cusp.conv_assoc :
    ∀ (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G]
      [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [μ.IsHaarMeasure] (e f h : G → ℂ) (C : ℝ),
      Continuous e → Integrable e μ → Continuous f → Integrable f μ → Continuous h → (∀ g, ‖h g‖ ≤ C) →
      (∀ x, conv μ e f x = f x) → ∀ x, conv μ f h x = conv μ e (conv μ f h) x := by sorry
