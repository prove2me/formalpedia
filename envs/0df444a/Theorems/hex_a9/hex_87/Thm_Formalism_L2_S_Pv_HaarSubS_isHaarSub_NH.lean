-- Prove2me | Theorems.hex_a9.hex_87.Thm_Formalism_L2_S_Pv_HaarSubS_isHaarSub_NH
-- name    : Formalism.L2.S.Pv.HaarSubS.isHaarSub_NH
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T23:27:47.177694+00:00
-- url     : https://prove2.me/theorems/a9871c27-1634-5994-9069-ec30f478be9e
-- title:
--   Haar Sub S: is Haar Sub NH
-- statement:
--   The Haar Sub S construction uses the is Haar Sub NH property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/TraceIntegralEstimates/HaarSubSAsm.lean#L115-L200
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/TraceIntegralEstimates/HaarSubSAsm.lean#L115-L200

import Mathlib
import Definitions.hex_75.hex_4e.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_EnergyInst
import Definitions.hex_01.hex_85.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_TraceIntegralEstimates_HaarSubS
import Definitions.hex_e9.hex_88.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_TraceIntegralEstimates_HJSpanLtZero
import Definitions.hex_28.hex_76.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_TraceIntegralEstimates_HaarSubSAsm
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod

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

theorem Formalism.L2.S.Pv.HaarSubS.isHaarSub_NH [LocallyCompactSpace G] [T2Space G] {S N H : Set G} {μN μH : Measure G}
    [SigmaFinite μN] [SigmaFinite μH]
    (hSc : IsClosed S) (h1 : (1 : G) ∈ S) (hmul : ∀ a ∈ S, ∀ b ∈ S, a * b ∈ S) (hinv : ∀ a ∈ S, a⁻¹ ∈ S)
    (hHc : IsCompact H) (hHinv : ∀ h ∈ H, h⁻¹ ∈ H) (hnorm : ∀ h ∈ H, ∀ n ∈ N, h * n * h⁻¹ ∈ N)
    (hNH : ∀ n ∈ N, ∀ h ∈ H, n * h ∈ S) (hdec : ∀ s ∈ S, ∃ n ∈ N, ∃ h ∈ H, s = n * h)
    (hN0 : μN ≠ 0) (hNc : μN Nᶜ = 0) (hNl : ∀ n ∈ N, μN.map (fun x => n * x) = μN)
    (hH0 : μH ≠ 0) (hHcc : μH Hᶜ = 0) (hHl : ∀ h ∈ H, μH.map (fun x => h * x) = μH)
    (hNk : ∀ K : Set G, IsCompact K → μN K < ⊤) (hNr : ∀ n ∈ N, μN.map (fun x => x * n) = μN)
    (hNi : μN.map (fun x => x⁻¹) = μN) (hconj : ∀ h ∈ H, μN.map (fun x => h * x * h⁻¹) = μN)
    (hHf : IsFiniteMeasure μH) (hHr : ∀ h ∈ H, μH.map (fun x => x * h) = μH)
    (hHi : μH.map (fun x => x⁻¹) = μH) :
    IsHaarSub S ((μN.prod μH).map (fun p => p.1 * p.2)) := by sorry
