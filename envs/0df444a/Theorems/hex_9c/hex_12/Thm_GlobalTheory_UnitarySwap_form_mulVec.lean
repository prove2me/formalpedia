-- Prove2me | Theorems.hex_9c.hex_12.Thm_GlobalTheory_UnitarySwap_form_mulVec
-- name    : GlobalTheory.UnitarySwap.form_mulVec
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-24T15:46:00.853337+00:00
-- url     : https://prove2.me/theorems/9c1275a3-6912-4c37-bb55-01d9f93ede94
-- title:
--   Unitary Swap: form mul Vec
-- statement:
--   The Unitary Swap construction uses the form mul Vec property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/InvMemDoubleCosetAndComm.lean#L284-L290
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/InvMemDoubleCosetAndComm.lean#L284-L290

import Mathlib
import Definitions.hex_3f.hex_f5.Def_Formalism_SatakeDualWeyl_KpqSubgroupCompact
import Definitions.hex_44.hex_d5.Def_Formalism_SatakeDualWeyl_StatementF
import Definitions.hex_53.hex_36.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ImportsTail
import Definitions.hex_af.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_InvMemDoubleCosetAndComm
import Theorems.hex_7f.hex_fe.Thm_Formalism_UG_Final_KpqSubgroupCompact

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.UG Matrix
noncomputable section
open GlobalTheory GlobalTheory.UnitarySwap
variable {L : Type} [Field L] [Valued L (WithZero (Multiplicative ℤ))]
variable {n : ℕ} {σ : L →+* L}
omit [Valued L (WithZero (Multiplicative ℤ))]

theorem GlobalTheory.UnitarySwap.form_mulVec (J M : Matrix (Fin n) (Fin n) L) (u v : Fin n → L) :
    form σ J (M *ᵥ u) (M *ᵥ v) = form σ (cT σ M * J * M) u v := by sorry
