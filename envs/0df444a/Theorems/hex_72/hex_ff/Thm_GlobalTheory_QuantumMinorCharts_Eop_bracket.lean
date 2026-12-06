-- Prove2me | Theorems.hex_72.hex_ff.Thm_GlobalTheory_QuantumMinorCharts_Eop_bracket
-- name    : GlobalTheory.QuantumMinorCharts.Eop_bracket
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-05T19:46:05.001714+00:00
-- url     : https://prove2.me/theorems/72ffa0b5-247b-5913-b7de-ef9cfc3274b6
-- title:
--   Quantum Minor Charts: Eop bracket
-- statement:
--   The Quantum Minor Charts construction uses the Eop bracket property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CommuteOfMemZalg.lean#L366-L377
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CommuteOfMemZalg.lean#L366-L377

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
open GlobalTheory.CuspRep NumberField
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E] {a : ℕ}

theorem GlobalTheory.QuantumMinorCharts.Eop_bracket (τ τ' : E →+* ℂ) (i j k l : Fin a) :
    Eop τ i j * Eop τ' k l - Eop τ' k l * Eop τ i j =
      (1 / 4 : ℂ) • ((lieS E a i j (atEmb τ 1) * lieS E a k l (atEmb τ' 1) - lieS E a k l (atEmb τ' 1) * lieS E a i j (atEmb τ 1))
        - Complex.I • (lieS E a i j (atEmb τ 1) * lieS E a k l (atEmb τ' Complex.I)
            - lieS E a k l (atEmb τ' Complex.I) * lieS E a i j (atEmb τ 1))
        - Complex.I • (lieS E a i j (atEmb τ Complex.I) * lieS E a k l (atEmb τ' 1)
            - lieS E a k l (atEmb τ' 1) * lieS E a i j (atEmb τ Complex.I))
        + (Complex.I * Complex.I) • (lieS E a i j (atEmb τ Complex.I) * lieS E a k l (atEmb τ' Complex.I)
            - lieS E a k l (atEmb τ' Complex.I) * lieS E a i j (atEmb τ Complex.I))) := by sorry
