-- Prove2me | Theorems.hex_ae.hex_7d.Thm_UpperTheory_Lit_Cusp_conv_band
-- name    : UpperTheory.Lit.Cusp.conv_band
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T08:21:55.417399+00:00
-- url     : https://prove2.me/theorems/ae7d93b2-d06c-542e-8f17-2ec79fb60e97
-- title:
--   Cusp: conv band
-- statement:
--   The Cusp construction uses the conv band property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/ThetaCorrespondence/RealBands/BandKill.lean#L9-L56
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/ThetaCorrespondence/RealBands/BandKill.lean#L9-L56

import Mathlib
import Definitions.hex_87.hex_ab.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_RealBands_IsBand
import Definitions.hex_68.hex_ac.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_RealBands_EigBand
import Definitions.hex_7c.hex_eb.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_RealBands_Fourier
import Definitions.hex_50.hex_55.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_RealBands_BandKill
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

theorem UpperTheory.Lit.Cusp.conv_band :
    ∀ (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G]
      [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [μ.IsHaarMeasure] (N : Set G) (a : ℝ → G) (H : G → ℝ) (f h : G → ℂ),
      IsRay N a H → Continuous f → Integrable f μ → Kills μ N a f → IsBand N H h → ∀ x, conv μ f h x = 0 := by sorry
