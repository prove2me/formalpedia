-- Prove2me | Theorems.hex_a0.hex_44.Thm_GlobalTheory_HatNF_HatCommutators_cb_mem
-- name    : GlobalTheory.HatNF.HatCommutators.cb_mem
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T05:49:08.085055+00:00
-- url     : https://prove2.me/theorems/a044cd97-f685-4b1f-9ddf-6c5989b10cc0
-- title:
--   Hat Commutators: cb mem
-- statement:
--   The Hat Commutators construction uses the cb mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/R0MemNfSpanOfHatHyp.lean#L46-L46
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/R0MemNfSpanOfHatHyp.lean#L46-L46

import Mathlib
import Definitions.hex_8c.hex_01.Def_Development_AbelianVarietyTheory_Definitions_Jets_SameFns
import Definitions.hex_b6.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_R0MemNfSpanOfHatHyp
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.R Formalism.FourierDecayAlt.Wd Formalism.FourierDecayAlt.Fr Formalism.REAL Formalism.QuantumDeterminants MeasureTheory GlobalTheory.HatNF
open GlobalTheory GlobalTheory.HatNF GlobalTheory.HatNF.HatCommutators
variable {A : Type} [Ring A] [Algebra ℂ A]
variable {r : ℕ} (L : LevelData A r)

theorem GlobalTheory.HatNF.HatCommutators.cb_mem (l : Fin r) : L.cb l ∈ L.fns := by sorry
