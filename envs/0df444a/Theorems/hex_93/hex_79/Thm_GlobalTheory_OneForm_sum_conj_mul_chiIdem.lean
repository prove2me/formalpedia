-- Prove2me | Theorems.hex_93.hex_79.Thm_GlobalTheory_OneForm_sum_conj_mul_chiIdem
-- name    : GlobalTheory.OneForm.sum_conj_mul_chiIdem
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T20:17:34.444586+00:00
-- url     : https://prove2.me/theorems/93798404-f734-5c23-afc1-a138238d3572
-- title:
--   One Form: sum conj mul chi Idem
-- statement:
--   The One Form construction uses the sum conj mul chi Idem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/OneVectorOfMultiplicityOne.lean#L51-L73
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/OneVectorOfMultiplicityOne.lean#L51-L73

import Mathlib
import Definitions.hex_9e.hex_f2.Def_Formalism_LocalToGlobal_IndefiniteReal_ConcretePkgSpec
import Definitions.hex_a8.hex_ba.Def_Formalism_SharpRestriction_Divisibility_PrimeDegreeVariant
import Definitions.hex_bc.hex_9c.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_CuspidalInducedCharacter
import Definitions.hex_22.hex_76.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CuspidalIdempotentCharacters
import Definitions.hex_20.hex_33.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OneVectorOfMultiplicityOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Module NumberField
open Formalism.DivisionValues Formalism.L2.Indef Formalism.L2.DIV Formalism.IndefR.Cx
open GlobalTheory GlobalTheory.OneForm
variable {K : Type} [Field K] [CharZero K] {G : Type} [Group G] [Fintype G]

theorem GlobalTheory.OneForm.sum_conj_mul_chiIdem {χ : G → K} (h : IsAbsIrrChar χ) (s : G) (a : K) :
    χ 1 • ∑ g : G, MonoidAlgebra.single g (1 : K) * MonoidAlgebra.single s a * MonoidAlgebra.single g⁻¹ (1 : K) * chiIdem χ =
      ((Fintype.card G : K) * (a * χ s)) • chiIdem χ := by sorry
