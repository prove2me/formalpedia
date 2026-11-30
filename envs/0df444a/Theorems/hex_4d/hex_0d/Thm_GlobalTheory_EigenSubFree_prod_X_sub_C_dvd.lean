-- Prove2me | Theorems.hex_4d.hex_0d.Thm_GlobalTheory_EigenSubFree_prod_X_sub_C_dvd
-- name    : GlobalTheory.EigenSubFree.prod_X_sub_C_dvd
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T10:31:28.489194+00:00
-- url     : https://prove2.me/theorems/4d0dcee4-43f1-481a-8ced-a73049ac41bd
-- title:
--   Eigen Sub Free: prod X sub C dvd
-- statement:
--   The Eigen Sub Free construction uses the prod X sub C dvd property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PiEigenSublatticeFreeEqDifferentScaled.lean#L9-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PiEigenSublatticeFreeEqDifferentScaled.lean#L9-L23

import Mathlib
import Definitions.hex_54.hex_27.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_QuotientEigenDifference
import Definitions.hex_77.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PiEigenSublatticeFreeEqDifferentScaled
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped NNReal
open GlobalTheory GlobalTheory.EigenSubFree
open GlobalTheory.IndefiniteRowSideFullHecke.QuotientEigenDifference Polynomial

theorem GlobalTheory.EigenSubFree.prod_X_sub_C_dvd {O ι : Type} [CommRing O] [IsDomain O] (T : Finset ι)
    (c : ι → O) (hc : Set.InjOn c (↑T : Set ι)) (f : Polynomial O)
    (hf : ∀ j ∈ T, f.eval (c j) = 0) :
    (∏ i ∈ T, (X - C (c i))) ∣ f := by sorry
