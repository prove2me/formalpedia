-- Prove2me | Theorems.hex_c3.hex_80.Thm_Formalism_L2_S_Pv_HaarSubS_lint_inv
-- name    : Formalism.L2.S.Pv.HaarSubS.lint_inv
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T23:27:48.554176+00:00
-- url     : https://prove2.me/theorems/c38056cf-f752-5cd4-a583-6e4b9e03508f
-- title:
--   Haar Sub S: lint inv
-- statement:
--   The Haar Sub S construction uses the lint inv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/TraceIntegralEstimates/HaarSubSAsm.lean#L86-L113
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/TraceIntegralEstimates/HaarSubSAsm.lean#L86-L113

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

theorem Formalism.L2.S.Pv.HaarSubS.lint_inv {μN μH : Measure G} [SFinite μN] [SFinite μH] {H : Set G}
    (hNi : μN.map (fun x => x⁻¹) = μN) (hHi : μH.map (fun x => x⁻¹) = μH)
    (hconj : ∀ h ∈ H, μN.map (fun x => h * x * h⁻¹) = μN) (hinvH : ∀ h ∈ H, h⁻¹ ∈ H)
    (h0H : μH Hᶜ = 0) (f : G → ℝ≥0∞) (hf : Measurable f) :
    ∫⁻ n, ∫⁻ h, f ((n * h)⁻¹) ∂μH ∂μN = ∫⁻ n, ∫⁻ h, f (n * h) ∂μH ∂μN := by sorry
