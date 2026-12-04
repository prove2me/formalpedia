-- Prove2me | Theorems.hex_5c.hex_7c.Thm_Formalism_L2_SG_Pf_FormAllPf_fd_meas_eq
-- name    : Formalism.L2.SG.Pf.FormAllPf.fd_meas_eq
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T16:06:19.380212+00:00
-- url     : https://prove2.me/theorems/5c7cc9ee-204b-58fc-be7e-e1a382b267b7
-- title:
--   Form All Pf: fd meas eq
-- statement:
--   The Form All Pf construction uses the fd meas eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/FormAll.lean#L52-L66
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/FormAll.lean#L52-L66

import Mathlib
import Definitions.hex_a8.hex_f2.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_NilradicalLatticeZMemSpan
import Definitions.hex_6b.hex_47.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_RankOneTensors
import Definitions.hex_68.hex_8a.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_FormAll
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

theorem Formalism.L2.SG.Pf.FormAllPf.fd_meas_eq (μR : Measure G) (R : Set G) (hR : μR Rᶜ = 0) (Γ0 : Subgroup G) [Countable Γ0]
    (hinv : ∀ s ∈ Γ0, μR.map (fun x => s * x) = μR) (A K : Set G) (hA : MeasurableSet A) (hK : MeasurableSet K)
    (hAu : ∀ r ∈ R, ∃! s, s ∈ Γ0 ∧ s * r ∈ A) (hKu : ∀ r ∈ R, ∃! s, s ∈ Γ0 ∧ s * r ∈ K) : μR A = μR K := by sorry
