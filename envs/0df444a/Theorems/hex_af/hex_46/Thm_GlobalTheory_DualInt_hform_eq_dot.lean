-- Prove2me | Theorems.hex_af.hex_46.Thm_GlobalTheory_DualInt_hform_eq_dot
-- name    : GlobalTheory.DualInt.hform_eq_dot
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T03:56:20.436435+00:00
-- url     : https://prove2.me/theorems/af4605a0-911d-5fec-a077-80af91890a83
-- title:
--   Dual Int: hform eq dot
-- statement:
--   The Dual Int construction uses the hform eq dot property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/InvMulVecStarMemDual.lean#L21-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/InvMulVecStarMemDual.lean#L21-L24

import Mathlib
import Definitions.hex_e4.hex_54.Def_Formalism_LocalToGlobal_GlobalTheory_HLatOpsP
import Definitions.hex_46.hex_cb.Def_Formalism_HarderNarasimhan_FinalCor
import Definitions.hex_ba.hex_ac.Def_Formalism_QuotientMetricDivisors_ReductionLemmaZero
import Definitions.hex_fd.hex_0b.Def_Formalism_QuotientMetricDivisors_FinalW
import Definitions.hex_6b.hex_19.Def_Formalism_LocalToGlobal_Divisibility_FramesLemmas
import Definitions.hex_f1.hex_70.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_InvMulVecStarMemDual
import Theorems.hex_d7.hex_8e.Thm_Formalism_DivisionValues_RationalHermitianForm_hform_eq_dot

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
open GlobalTheory GlobalTheory.DualInt

theorem GlobalTheory.DualInt.hform_eq_dot {K : Type} [Field K] [NumberField K] [StarRing K] {n : ℕ}
    (H : Matrix (Fin n) (Fin n) K) (a b : Fin n → K) :
    hform H a b = star a ⬝ᵥ H *ᵥ b := by sorry
