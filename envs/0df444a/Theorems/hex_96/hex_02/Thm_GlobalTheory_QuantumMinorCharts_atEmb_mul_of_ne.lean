-- Prove2me | Theorems.hex_96.hex_02.Thm_GlobalTheory_QuantumMinorCharts_atEmb_mul_of_ne
-- name    : GlobalTheory.QuantumMinorCharts.atEmb_mul_of_ne
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-05T20:46:33.065882+00:00
-- url     : https://prove2.me/theorems/9602dbaf-7d08-5c9f-8546-8129de9dacbb
-- title:
--   Quantum Minor Charts: at Emb mul of ne
-- statement:
--   The Quantum Minor Charts construction uses the at Emb mul of ne property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CommuteOfMemZalg.lean#L394-L402
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CommuteOfMemZalg.lean#L394-L402

import Mathlib
import Definitions.hex_27.hex_33.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CoreFinite
import Definitions.hex_c4.hex_bf.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CentralNilGL
import Definitions.hex_7c.hex_fc.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__LanglandsSquareIntegrable_df33a606a46bb65f
import Definitions.hex_b9.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CommuteOfMemZalg
import Theorems.hex_de.hex_a3.Thm_GlobalTheory_CuspRep_atEmb_mul_of_ne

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

theorem GlobalTheory.QuantumMinorCharts.atEmb_mul_of_ne {τ τ' : E →+* ℂ} (h : InfinitePlace.mk τ ≠ InfinitePlace.mk τ') (z w : ℂ) :
    atEmb τ z * atEmb τ' w = 0 := by sorry
