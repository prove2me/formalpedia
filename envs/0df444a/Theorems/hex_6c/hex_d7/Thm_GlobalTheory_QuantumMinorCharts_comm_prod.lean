-- Prove2me | Theorems.hex_6c.hex_d7.Thm_GlobalTheory_QuantumMinorCharts_comm_prod
-- name    : GlobalTheory.QuantumMinorCharts.comm_prod
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-05T20:46:17.859984+00:00
-- url     : https://prove2.me/theorems/6cd732bd-5b50-59d8-9220-2a66f6fe1e08
-- title:
--   Quantum Minor Charts: comm prod
-- statement:
--   The Quantum Minor Charts construction uses the comm prod property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CommuteOfMemZalg.lean#L16-L36
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CommuteOfMemZalg.lean#L16-L36

import Mathlib
import Definitions.hex_27.hex_33.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CoreFinite
import Definitions.hex_c4.hex_bf.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CentralNilGL
import Definitions.hex_7c.hex_fc.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__LanglandsSquareIntegrable_df33a606a46bb65f
import Definitions.hex_b9.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CommuteOfMemZalg
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod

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

theorem GlobalTheory.QuantumMinorCharts.comm_prod (x : A) : ∀ {n : ℕ} (f : Fin n → A),
    x * (List.ofFn f).prod - (List.ofFn f).prod * x =
      ∑ k, (List.ofFn (Function.update f k (x * f k - f k * x))).prod
  := by sorry
