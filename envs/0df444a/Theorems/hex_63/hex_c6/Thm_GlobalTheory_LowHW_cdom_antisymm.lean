-- Prove2me | Theorems.hex_63.hex_c6.Thm_GlobalTheory_LowHW_cdom_antisymm
-- name    : GlobalTheory.LowHW.cdom_antisymm
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T16:16:13.826835+00:00
-- url     : https://prove2.me/theorems/63c6c86b-56cf-5ef8-a68f-701a61f4bbd2
-- title:
--   Low HW: cdom antisymm
-- statement:
--   The Low HW construction uses the cdom antisymm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EqLowKOfLeLowKSub.lean#L23-L58
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EqLowKOfLeLowKSub.lean#L23-L58

import Mathlib
import Definitions.hex_36.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SmoothReal
import Definitions.hex_51.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MemUJsetOfKset
import Definitions.hex_d9.hex_96.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EqLowKOfLeLowKSub
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Finset Formalism.MainNotions.S
open scoped InnerProductSpace
open GlobalTheory GlobalTheory.LowHW

theorem GlobalTheory.LowHW.cdom_antisymm {n : ℕ} {ε : Fin n → Bool} {μ Λ : Fin n → ℝ} (h1 : CDom ε μ Λ) (h2 : CDom ε Λ μ) :
    μ = Λ := by sorry
