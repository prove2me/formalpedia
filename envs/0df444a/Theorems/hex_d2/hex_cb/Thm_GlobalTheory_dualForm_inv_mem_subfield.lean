-- Prove2me | Theorems.hex_d2.hex_cb.Thm_GlobalTheory_dualForm_inv_mem_subfield
-- name    : GlobalTheory.dualForm_inv_mem_subfield
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T03:54:38.498389+00:00
-- url     : https://prove2.me/theorems/d2cb9048-973f-42f0-9b75-be88c34ab167
-- title:
--   Global Theory: dual Form inv mem subfield
-- statement:
--   The Global Theory construction uses the dual Form inv mem subfield property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/DualFormInvMemSubfield.lean#L31-L36
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/DualFormInvMemSubfield.lean#L31-L36

import Mathlib
import Definitions.hex_e4.hex_54.Def_Formalism_LocalToGlobal_GlobalTheory_HLatOpsP
import Definitions.hex_46.hex_cb.Def_Formalism_HarderNarasimhan_FinalCor
import Definitions.hex_ba.hex_ac.Def_Formalism_QuotientMetricDivisors_ReductionLemmaZero
import Definitions.hex_fd.hex_0b.Def_Formalism_QuotientMetricDivisors_FinalW
import Definitions.hex_6b.hex_19.Def_Formalism_LocalToGlobal_Divisibility_FramesLemmas
import Definitions.hex_56.hex_75.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_DualFormInvMemSubfield
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module NumberField IsDedekindDomain Formalism.BasicNotions Formalism.DivisionValues
open scoped Matrix ComplexOrder
noncomputable section
open GlobalTheory

theorem GlobalTheory.dualForm_inv_mem_subfield {K : Type} [Field K] (K0 : Subfield K) {n : ℕ}
    (H : Matrix (Fin n) (Fin n) K) (hH : ∀ i j, H i j ∈ K0) (i j : Fin n) : H⁻¹ i j ∈ K0 := by sorry
