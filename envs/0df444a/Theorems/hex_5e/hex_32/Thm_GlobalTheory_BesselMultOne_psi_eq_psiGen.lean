-- Prove2me | Theorems.hex_5e.hex_32.Thm_GlobalTheory_BesselMultOne_psi_eq_psiGen
-- name    : GlobalTheory.BesselMultOne.psi_eq_psiGen
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T23:32:47.571592+00:00
-- url     : https://prove2.me/theorems/5e32c822-cc07-546a-85b8-b346107f4df8
-- title:
--   Bessel Mult One: psi eq psi Gen
-- statement:
--   The Bessel Mult One construction uses the psi eq psi Gen property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/BesselOneOfUniq.lean#L9-L13
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/BesselOneOfUniq.lean#L9-L13

import Mathlib
import Definitions.hex_e6.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_ExistsPeriodMapDet
import Definitions.hex_a5.hex_a9.Def_Formalism_PeriodIntegrals_BesselMapUniq
import Definitions.hex_6f.hex_08.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_BesselOneOfUniq
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.Mom
open GlobalTheory GlobalTheory.BesselMultOne

theorem GlobalTheory.BesselMultOne.psi_eq_psiGen (k r : ℕ) (z : Fin (2 * r + k + 1) → ℂ) (c : ℂ) :
    Formalism.QuantumDeterminants.psi k r z c = PI.BesselMapUniq.psiGen k r z (fun _ => c) := by sorry
