-- Prove2me | Theorems.hex_6a.hex_d5.Thm_GlobalTheory_QuantumMinorCharts_atEmb_conj
-- name    : GlobalTheory.QuantumMinorCharts.atEmb_conj
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-05T20:46:28.145856+00:00
-- url     : https://prove2.me/theorems/6ad58c90-7960-5eeb-b376-045da76acb1f
-- title:
--   Quantum Minor Charts: at Emb conj
-- statement:
--   The Quantum Minor Charts construction uses the at Emb conj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CommuteOfMemZalg.lean#L405-L418
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CommuteOfMemZalg.lean#L405-L418

import Mathlib
import Definitions.hex_27.hex_33.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CoreFinite
import Definitions.hex_c4.hex_bf.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CentralNilGL
import Definitions.hex_7c.hex_fc.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__LanglandsSquareIntegrable_df33a606a46bb65f
import Definitions.hex_b9.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CommuteOfMemZalg
import Theorems.hex_2e.hex_fb.Thm_GlobalTheory_CuspRep_atEmb_conj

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

theorem GlobalTheory.QuantumMinorCharts.atEmb_conj {τ τ' : E →+* ℂ} (h : InfinitePlace.mk τ = InfinitePlace.mk τ') (hne : τ ≠ τ') (w : ℂ) :
    atEmb τ' w = atEmb τ (starRingEnd ℂ w) := by sorry
