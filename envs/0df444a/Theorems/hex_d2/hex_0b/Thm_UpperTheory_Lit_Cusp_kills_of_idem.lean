-- Prove2me | Theorems.hex_d2.hex_0b.Thm_UpperTheory_Lit_Cusp_kills_of_idem
-- name    : UpperTheory.Lit.Cusp.kills_of_idem
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T08:34:15.771861+00:00
-- url     : https://prove2.me/theorems/d20b8845-ae75-5bb3-83a0-4f1909686e34
-- title:
--   Cusp: kills of idem
-- statement:
--   The Cusp construction uses the kills of idem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/ThetaCorrespondence/RealBands/KillsOfIdem.lean#L11-L73
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/ThetaCorrespondence/RealBands/KillsOfIdem.lean#L11-L73

import Mathlib
import Definitions.hex_87.hex_ab.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_RealBands_IsBand
import Definitions.hex_ee.hex_80.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_RealBands_ConvEig
import Definitions.hex_e3.hex_ee.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_RealBands_ConvAssoc
import Definitions.hex_e4.hex_2f.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_RealBands_ExistsCompactTail
import Definitions.hex_64.hex_8c.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_RealBands_OpLeHalf
import Definitions.hex_15.hex_92.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_RealBands_KillsOfIdem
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

theorem UpperTheory.Lit.Cusp.kills_of_idem :
    ∀ (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G]
      [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [μ.IsHaarMeasure] (N : Set G) (a : ℝ → G) (H : G → ℝ) (e : G → ℂ),
      IsRay N a H → Continuous e → Integrable e μ → (∀ x, conv μ e e x = e x) → Kills μ N a e := by sorry
