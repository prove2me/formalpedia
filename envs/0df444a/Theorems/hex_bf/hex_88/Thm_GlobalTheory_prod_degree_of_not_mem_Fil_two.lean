-- Prove2me | Theorems.hex_bf.hex_88.Thm_GlobalTheory_prod_degree_of_not_mem_Fil_two
-- name    : GlobalTheory.prod_degree_of_not_mem_Fil_two
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T18:14:41.88941+00:00
-- url     : https://prove2.me/theorems/bf882939-dc61-5a8c-9854-ca99c1ef8934
-- title:
--   Global Theory: prod degree of not mem Fil two
-- statement:
--   The Global Theory construction uses the prod degree of not mem Fil two property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ProdDegreeOfNotMemFilTwo.lean#L19-L36
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ProdDegreeOfNotMemFilTwo.lean#L19-L36

import Mathlib
import Definitions.hex_e8.hex_de.Def_Development_AbelianVarietyTheory_Statements_PlaceShiftStatements_LtChar
import Definitions.hex_9b.hex_55.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ProdDegreeOfNotMemFilTwo
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations TensorProduct GlobalTheory.PZ GlobalTheory.PMC
open GlobalTheory

theorem GlobalTheory.prod_degree_of_not_mem_Fil_two : ∀ (l : ℕ) [Fact l.Prime] (P : LocPrime l) (K : FinExt l) {ι : Type} (s : Finset ι) (x : ι → P.R.BdR) (i₀ : ι), i₀ ∈ s →
    (∀ i ∈ s, x i ∈ (P.PD K).Fil 0) → x i₀ ∈ (P.PD K).Fil 1 → (∏ i ∈ s, x i) ∉ (P.PD K).Fil 2 →
    x i₀ ∉ (P.PD K).Fil 2 ∧ ∀ i ∈ s, i ≠ i₀ → x i ∉ (P.PD K).Fil 1 := by sorry
