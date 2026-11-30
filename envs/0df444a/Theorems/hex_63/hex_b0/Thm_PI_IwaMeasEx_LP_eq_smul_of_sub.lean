-- Prove2me | Theorems.hex_63.hex_b0.Thm_PI_IwaMeasEx_LP_eq_smul_of_sub
-- name    : PI.IwaMeasEx.LP.eq_smul_of_sub
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-30T16:03:06.380362+00:00
-- url     : https://prove2.me/theorems/63b0ab75-7e79-5089-8745-c81159385e9c
-- title:
--   LP: eq smul of sub
-- statement:
--   The LP construction uses the eq smul of sub property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/IwasawaMeasureExistence/EqSmulOfSub.lean#L40-L51
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/IwasawaMeasureExistence/EqSmulOfSub.lean#L40-L51

import Definitions.hex_a9.hex_8b.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_IwasawaMeasureExistence_TBlkEqTFMulProdTV
import Definitions.hex_1a.hex_57.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_IwasawaMeasureExistence_EqSmulOfSub
import Theorems.hex_4f.hex_8d.Thm_Formalism_NormUnitaryCountingLemmas_Final_n1

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PI PI.IwaMeasEx PI.IwaMeasEx.LP
open MeasureTheory MeasureTheory.Measure Topology Set NumberField
open scoped ENNReal NNReal
open Formalism.MainNotions.S Formalism.MainNotions.BridgeLemma Formalism.L2.S.S7.WittLeviSubgroups PI.IwaMeasEx.AfT
variable {G : Type} [TopologicalSpace G] [Group G] [IsTopologicalGroup G] [LocallyCompactSpace G]
  [SecondCountableTopology G] [T2Space G] [MeasurableSpace G] [BorelSpace G]

theorem PI.IwaMeasEx.LP.eq_smul_of_sub (H : Subgroup G) (hc : IsClosed (H : Set G)) {μ1 μ2 : Measure G} (n1 : μ1 ≠ 0)
    (s1 : μ1 (H : Set G)ᶜ = 0) (c1 : ∀ s : Set G, IsCompact s → μ1 s ≠ ⊤) (i1 : ∀ h ∈ H, μ1.map (fun x => h * x) = μ1)
    (n2 : μ2 ≠ 0) (s2 : μ2 (H : Set G)ᶜ = 0) (c2 : ∀ s : Set G, IsCompact s → μ2 s ≠ ⊤)
    (i2 : ∀ h ∈ H, μ2.map (fun x => h * x) = μ2) : ∃ κ : ℝ≥0∞, κ ≠ 0 ∧ κ ≠ ⊤ ∧ μ2 = κ • μ1 := by sorry
