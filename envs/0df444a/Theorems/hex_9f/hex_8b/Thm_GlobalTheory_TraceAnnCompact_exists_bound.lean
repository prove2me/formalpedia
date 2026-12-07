-- Prove2me | Theorems.hex_9f.hex_8b.Thm_GlobalTheory_TraceAnnCompact_exists_bound
-- name    : GlobalTheory.TraceAnnCompact.exists_bound
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T15:13:28.781488+00:00
-- url     : https://prove2.me/theorems/9f8bdd16-30e2-52ba-9289-f9ef97982b54
-- title:
--   Trace Ann Compact: exists bound
-- statement:
--   The Trace Ann Compact construction uses the exists bound property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TraceCharacterAnnihilatorCompact.lean#L9-L25
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TraceCharacterAnnihilatorCompact.lean#L9-L25

import Mathlib
import Definitions.hex_a9.hex_23.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UAtMemIsoB
import Definitions.hex_ea.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TraceCharacterAnnihilatorCompact
import Theorems.hex_84.hex_a7.Thm_GlobalTheory_AdLat_Translate_exists_bound
import Theorems.hex_f0.hex_80.Thm_GlobalTheory_CuspRep_exists_bound
import Theorems.hex_c6.hex_90.Thm_GlobalTheory_UnitaryTheta_KerSum_exists_bound
import Theorems.hex_d5.hex_aa.Thm_GlobalTheory_WeilVacMove_exists_bound

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Filter NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.ConeSoB
open scoped TensorProduct GlobalTheory.VacAny
open Matrix
open GlobalTheory GlobalTheory.TraceAnnCompact

theorem GlobalTheory.TraceAnnCompact.exists_bound {K : Type} [NormedField K] (ψ : AddChar K ℂ) (hψ : ψ ≠ 1) {V : Set K} (hV : V ∈ nhds (0 : K)) :
    ∃ C : ℝ, ∀ x : K, (∀ a ∈ V, ψ (a * x) = 1) → ‖x‖ ≤ C := by sorry
