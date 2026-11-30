-- Prove2me | Theorems.hex_5f.hex_fd.Thm_GlobalTheory_PhaseLipschitz_hasTemperateGrowth_phase
-- name    : GlobalTheory.PhaseLipschitz.hasTemperateGrowth_phase
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-24T19:49:23.079328+00:00
-- url     : https://prove2.me/theorems/5ffd09e1-d98e-4d91-845a-25a9c89fe945
-- title:
--   Phase Lipschitz: has Temperate Growth phase
-- statement:
--   The Phase Lipschitz construction uses the has Temperate Growth phase property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SchwartzCharacterSeminormBound.lean#L90-L92
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SchwartzCharacterSeminormBound.lean#L90-L92

import Mathlib
import Definitions.hex_65.hex_fd.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_MetaplecticRepresentation
import Definitions.hex_4c.hex_10.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchwartzSeminormSmulLeftLinearPhaseLe
import Definitions.hex_99.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchwartzCharacterSeminormBound
import Theorems.hex_2b.hex_d6.Thm_GlobalTheory_LinPhaseSeminorm_hasTemperateGrowth_phase

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped SchwartzMap
open GlobalTheory.Published.Metaplectic
noncomputable section
open GlobalTheory GlobalTheory.PhaseLipschitz

theorem GlobalTheory.PhaseLipschitz.hasTemperateGrowth_phase {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (L : V →L[ℝ] ℝ) (k : ℝ) : Function.HasTemperateGrowth (fun y => eChar (L y + k)) := by sorry
