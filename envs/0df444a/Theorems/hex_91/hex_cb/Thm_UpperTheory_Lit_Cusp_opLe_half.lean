-- Prove2me | Theorems.hex_91.hex_cb.Thm_UpperTheory_Lit_Cusp_opLe_half
-- name    : UpperTheory.Lit.Cusp.opLe_half
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T08:22:04.81077+00:00
-- url     : https://prove2.me/theorems/91cb8a49-b7b1-594f-a625-94c136801e36
-- title:
--   Cusp: op Le half
-- statement:
--   The Cusp construction uses the op Le half property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/ThetaCorrespondence/RealBands/OpLeHalf.lean#L8-L74
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/ThetaCorrespondence/RealBands/OpLeHalf.lean#L8-L74

import Mathlib
import Definitions.hex_87.hex_ab.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_RealBands_IsBand
import Definitions.hex_1a.hex_fc.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_RealBands_Transl
import Definitions.hex_64.hex_8c.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_RealBands_OpLeHalf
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

theorem UpperTheory.Lit.Cusp.opLe_half :
    ∀ (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G]
      [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [μ.IsHaarMeasure] (N : Set G) (a : ℝ → G) (H : G → ℝ) (f : G → ℂ),
      IsRay N a H → Integrable f μ → ∃ s : ℝ, OpLe μ N a f s (1 / 2) := by sorry
