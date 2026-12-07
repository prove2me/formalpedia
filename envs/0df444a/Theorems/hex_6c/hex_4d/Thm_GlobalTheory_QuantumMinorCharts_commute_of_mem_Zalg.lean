-- Prove2me | Theorems.hex_6c.hex_4d.Thm_GlobalTheory_QuantumMinorCharts_commute_of_mem_Zalg
-- name    : GlobalTheory.QuantumMinorCharts.commute_of_mem_Zalg
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-05T20:46:35.413018+00:00
-- url     : https://prove2.me/theorems/6c4d9532-9885-556f-b1f5-9c39d60e37fd
-- title:
--   Quantum Minor Charts: commute of mem Zalg
-- statement:
--   The Quantum Minor Charts construction uses the commute of mem Zalg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CommuteOfMemZalg.lean#L446-L454
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CommuteOfMemZalg.lean#L446-L454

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

theorem GlobalTheory.QuantumMinorCharts.commute_of_mem_Zalg {E : Type} [Field E] [NumberField E] [NumberField.IsTotallyComplex E] {a : ℕ}
    {z z' : Module.End ℂ ↥(GlobalTheory.CuspRep.Sm E a)} (hz : z ∈ GlobalTheory.CuspRep.Zalg E a) (hz' : z' ∈ GlobalTheory.CuspRep.Zalg E a) :
    Commute z z' := by sorry
