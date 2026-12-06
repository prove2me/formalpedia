-- Prove2me | Theorems.hex_ba.hex_2c.Thm_GlobalTheory_QuantumMinorCharts_Tm_sub_one
-- name    : GlobalTheory.QuantumMinorCharts.Tm_sub_one
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-05T20:46:10.818858+00:00
-- url     : https://prove2.me/theorems/ba2c3520-c708-5004-a623-f4cf57d632cf
-- title:
--   Quantum Minor Charts: Tm sub one
-- statement:
--   The Quantum Minor Charts construction uses the Tm sub one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CommuteOfMemZalg.lean#L99-L104
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CommuteOfMemZalg.lean#L99-L104

import Mathlib
import Definitions.hex_27.hex_33.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CoreFinite
import Definitions.hex_c4.hex_bf.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CentralNilGL
import Definitions.hex_7c.hex_fc.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__LanglandsSquareIntegrable_df33a606a46bb65f
import Definitions.hex_b9.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CommuteOfMemZalg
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

theorem GlobalTheory.QuantumMinorCharts.Tm_sub_one (e : Fin n → Fin n → A) (u : ℂ) (i j : Fin n) :
    Tm e (u - 1) i j = Tm e u i j - if i = j then 1 else 0 := by sorry
