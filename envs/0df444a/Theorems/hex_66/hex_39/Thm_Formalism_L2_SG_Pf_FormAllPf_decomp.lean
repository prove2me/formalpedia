-- Prove2me | Theorems.hex_66.hex_39.Thm_Formalism_L2_SG_Pf_FormAllPf_decomp
-- name    : Formalism.L2.SG.Pf.FormAllPf.decomp
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T11:28:37.641282+00:00
-- url     : https://prove2.me/theorems/6639ca24-68ae-53f4-8853-b7fe4bd8350b
-- title:
--   Form All Pf: decomp
-- statement:
--   The Form All Pf construction uses the decomp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/FormAll.lean#L16-L50
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/FormAll.lean#L16-L50

import Mathlib
import Definitions.hex_a8.hex_f2.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_NilradicalLatticeZMemSpan
import Definitions.hex_6b.hex_47.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_RankOneTensors
import Definitions.hex_68.hex_8a.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_FormAll
import Theorems.hex_d9.hex_8e.Thm_Formalism_CyclotomicNorms_Sqf_decomp
import Theorems.hex_59.hex_95.Thm_Formalism_MainNotions_LocalModelPeriodLattices_decomp

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.FormAllPf
open MeasureTheory Set
open scoped ENNReal
variable {G : Type*} [Group G] [MeasurableSpace G] [MeasurableMul G]

theorem Formalism.L2.SG.Pf.FormAllPf.decomp (μR : Measure G) (R : Set G) (hR : μR Rᶜ = 0) (Γ0 : Subgroup G) [Countable Γ0]
    (P Q : Set G) (hP : MeasurableSet P) (hQ : MeasurableSet Q) (hQu : ∀ r ∈ R, ∃! s, s ∈ Γ0 ∧ s * r ∈ Q) :
    μR P = ∑' s : Γ0, μR (P ∩ (fun x => (s : G) * x) ⁻¹' Q) := by sorry
