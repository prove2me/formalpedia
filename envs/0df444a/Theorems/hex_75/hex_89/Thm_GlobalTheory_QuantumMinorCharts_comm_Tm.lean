-- Prove2me | Theorems.hex_75.hex_89.Thm_GlobalTheory_QuantumMinorCharts_comm_Tm
-- name    : GlobalTheory.QuantumMinorCharts.comm_Tm
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-05T20:08:41.072667+00:00
-- url     : https://prove2.me/theorems/7589e19a-ec21-54d5-aecc-fd46fc3f8f24
-- title:
--   Quantum Minor Charts: comm Tm
-- statement:
--   The Quantum Minor Charts construction uses the comm Tm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CommuteOfMemZalg.lean#L82-L97
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CommuteOfMemZalg.lean#L82-L97

import Mathlib
import Definitions.hex_27.hex_33.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CoreFinite
import Definitions.hex_c4.hex_bf.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CentralNilGL
import Definitions.hex_7c.hex_fc.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__LanglandsSquareIntegrable_df33a606a46bb65f
import Definitions.hex_b9.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CommuteOfMemZalg
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.QuantumMinorCharts
open Equiv Formalism.REAL
variable {A : Type} [Ring A]
variable [Algebra ℂ A] {n : ℕ}

theorem GlobalTheory.QuantumMinorCharts.comm_Tm {e : Fin n → Fin n → A} (he : GlRel e) (u : ℂ) (p q i j : Fin n) :
    e p q * Tm e u i j - Tm e u i j * e p q = (if q = i then Tm e u p j else 0) - (if j = p then Tm e u i q else 0) := by sorry
