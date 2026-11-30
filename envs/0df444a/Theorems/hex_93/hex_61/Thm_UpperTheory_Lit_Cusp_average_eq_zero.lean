-- Prove2me | Theorems.hex_93.hex_61.Thm_UpperTheory_Lit_Cusp_average_eq_zero
-- name    : UpperTheory.Lit.Cusp.average_eq_zero
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T08:44:08.255133+00:00
-- url     : https://prove2.me/theorems/93614693-d53c-4c31-83a2-ba45b530ad47
-- title:
--   Cusp: average eq zero
-- statement:
--   The Cusp construction uses the average eq zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/ThetaCorrespondence/RealBands/Abstract.lean#L14-L31
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/ThetaCorrespondence/RealBands/Abstract.lean#L14-L31

import Mathlib
import Definitions.hex_87.hex_ab.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_RealBands_IsBand
import Definitions.hex_ee.hex_80.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_RealBands_ConvEig
import Definitions.hex_e3.hex_ee.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_RealBands_ConvAssoc
import Definitions.hex_99.hex_d8.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_RealBands_BandCc
import Definitions.hex_15.hex_92.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_RealBands_KillsOfIdem
import Definitions.hex_50.hex_55.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_RealBands_BandKill
import Definitions.hex_89.hex_2e.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_RealBands_Unfold
import Definitions.hex_03.hex_55.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_RealBands_EqZeroOfTest
import Definitions.hex_b9.hex_88.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_RealBands_Abstract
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

theorem UpperTheory.Lit.Cusp.average_eq_zero :
    ∀ (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G]
      [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [μ.IsHaarMeasure] (N : Set G) (a : ℝ → G) (H : G → ℝ)
      (ν : Measure G) [IsFiniteMeasureOnCompacts ν], ν Nᶜ = 0 → (∀ m ∈ N, ν.map (fun x => m * x) = ν) →
      IsRay N a H → ∀ e f : G → ℂ, Continuous e → Integrable e μ → Continuous f → Integrable f μ →
        (∀ x, conv μ e e x = e x) → (∀ x, conv μ e f x = f x) →
        ∀ x, (Continuous fun y => ∫ m, f (x * m * y) ∂ν) → ∀ y, ∫ m, f (x * m * y) ∂ν = 0 := by sorry
