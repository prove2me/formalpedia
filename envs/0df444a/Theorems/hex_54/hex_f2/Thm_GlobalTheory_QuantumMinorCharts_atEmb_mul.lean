-- Prove2me | Theorems.hex_54.hex_f2.Thm_GlobalTheory_QuantumMinorCharts_atEmb_mul
-- name    : GlobalTheory.QuantumMinorCharts.atEmb_mul
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-05T19:46:49.541461+00:00
-- url     : https://prove2.me/theorems/54f20e56-e253-52a2-bc90-c28330b530ed
-- title:
--   Quantum Minor Charts: at Emb mul
-- statement:
--   The Quantum Minor Charts construction uses the at Emb mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CommuteOfMemZalg.lean#L380-L384
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CommuteOfMemZalg.lean#L380-L384

import Mathlib
import Definitions.hex_27.hex_33.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CoreFinite
import Definitions.hex_c4.hex_bf.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CentralNilGL
import Definitions.hex_7c.hex_fc.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__LanglandsSquareIntegrable_df33a606a46bb65f
import Definitions.hex_b9.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CommuteOfMemZalg
import Theorems.hex_53.hex_08.Thm_GlobalTheory_CuspRep_atEmb_mul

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
open GlobalTheory.CuspRep NumberField
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E] {a : ℕ}
omit [NumberField E] [IsTotallyComplex E]

theorem GlobalTheory.QuantumMinorCharts.atEmb_mul (τ : E →+* ℂ) (z w : ℂ) : atEmb τ z * atEmb τ w = atEmb τ (z * w) := by sorry
