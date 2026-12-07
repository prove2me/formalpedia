-- Prove2me | Theorems.hex_cd.hex_97.Thm_GlobalTheory_QuantumMinorCharts_qminor_cols
-- name    : GlobalTheory.QuantumMinorCharts.qminor_cols
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-05T20:46:23.347831+00:00
-- url     : https://prove2.me/theorems/cd97eb2b-56be-530c-a99a-2f6d52f86ae7
-- title:
--   Quantum Minor Charts: qminor cols
-- statement:
--   The Quantum Minor Charts construction uses the qminor cols property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CommuteOfMemZalg.lean#L187-L198
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CommuteOfMemZalg.lean#L187-L198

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

theorem GlobalTheory.QuantumMinorCharts.qminor_cols {e : Fin n → Fin n → A} (he : GlRel e) {t : ℕ} (I J : Fin t → Fin n) (u : ℂ) {p q : Fin t}
    (hpq : p ≠ q) (h : J p = J q) : qminor e I J u = 0 := by sorry
