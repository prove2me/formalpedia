-- Prove2me | Theorems.hex_85.hex_28.Thm_Formalism_L2_S_Pv_HaarSubS_lint_right
-- name    : Formalism.L2.S.Pv.HaarSubS.lint_right
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T23:27:54.275486+00:00
-- url     : https://prove2.me/theorems/8528a4f6-d753-50b6-baac-8b0b36686125
-- title:
--   Haar Sub S: lint right
-- statement:
--   The Haar Sub S construction uses the lint right property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/TraceIntegralEstimates/HaarSubSAsm.lean#L57-L84
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/TraceIntegralEstimates/HaarSubSAsm.lean#L57-L84

import Mathlib
import Definitions.hex_75.hex_4e.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_EnergyInst
import Definitions.hex_01.hex_85.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_TraceIntegralEstimates_HaarSubS
import Definitions.hex_e9.hex_88.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_TraceIntegralEstimates_HJSpanLtZero
import Definitions.hex_28.hex_76.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_TraceIntegralEstimates_HaarSubSAsm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Measure NumberField Formalism.BasicNotions Formalism.MainNotions.S
open scoped ENNReal
open Formalism Formalism.L2 Formalism.L2.S Formalism.L2.S.Pv Formalism.L2.S.Pv.HaarSubS
open Formalism.L2.SG.HidaSetting Formalism.L2.SG.Pf.EnergyAbs
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]

theorem Formalism.L2.S.Pv.HaarSubS.lint_right {μN μH : Measure G} [SFinite μN] [SFinite μH] {N H : Set G} {n₀ h₀ : G}
    (hn₀ : n₀ ∈ N) (hh₀ : h₀ ∈ H) (hNr : ∀ n ∈ N, μN.map (fun x => x * n) = μN)
    (hHr : ∀ h ∈ H, μH.map (fun x => x * h) = μH) (hnorm : ∀ h ∈ H, ∀ n ∈ N, h * n * h⁻¹ ∈ N)
    (h0H : μH Hᶜ = 0) (f : G → ℝ≥0∞) (hf : Measurable f) :
    ∫⁻ n, ∫⁻ h, f (n * h * (n₀ * h₀)) ∂μH ∂μN = ∫⁻ n, ∫⁻ h, f (n * h) ∂μH ∂μN := by sorry
