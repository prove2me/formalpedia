-- Prove2me | Theorems.hex_84.hex_f4.Thm_GlobalTheory_TypeDim_Coset_perm_normal
-- name    : GlobalTheory.TypeDim.Coset.perm_normal
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T03:22:45.932919+00:00
-- url     : https://prove2.me/theorems/84f41725-4b08-42ea-8e78-b53c960b4639
-- title:
--   Coset: perm normal
-- statement:
--   The Coset construction uses the perm normal property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/BlockTriMemParab.lean#L15-L91
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/BlockTriMemParab.lean#L15-L91

import Mathlib
import Definitions.hex_68.hex_08.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_EvAtParabNeZero
import Definitions.hex_c9.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPermMatrixRepParabolicDoubleCoset
import Definitions.hex_28.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_BlockTriMemParab
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.PRep GlobalTheory.SplitWeil GlobalTheory.SmGL GlobalTheory.IndefiniteRowSideFullHecke.CuspidalSupportClasses GlobalTheory.TypeDim ValuativeRel
open scoped TensorProduct
open GlobalTheory GlobalTheory.TypeDim GlobalTheory.TypeDim.Coset

theorem GlobalTheory.TypeDim.Coset.perm_normal (r t : ℕ) (w₀ : Equiv.Perm (Fin (r + t))) :
    ∃ (v w u : Equiv.Perm (Fin (r + t))) (S : Finset (Fin r)),
      Nice r t w S ∧ Pres r t v ∧ Pres r t u ∧ w₀ = v * w * u := by sorry
