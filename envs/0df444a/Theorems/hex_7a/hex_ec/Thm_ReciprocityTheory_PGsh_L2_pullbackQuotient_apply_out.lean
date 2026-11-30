-- Prove2me | Theorems.hex_7a.hex_ec.Thm_ReciprocityTheory_PGsh_L2_pullbackQuotient_apply_out
-- name    : ReciprocityTheory.PGsh.L2.pullbackQuotient_apply_out
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-11-23T14:28:48.263383+00:00
-- url     : https://prove2.me/theorems/7aec1cec-a4c9-4cd3-b1fa-fcbf7127793c
-- title:
--   L2: pullback Quotient apply out
-- statement:
--   The L2 construction uses the pullback Quotient apply out property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/DualLattices/MemMapAugmentationIdealComapPullbackQuotient.lean#L18-L27
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/DualLattices/MemMapAugmentationIdealComapPullbackQuotient.lean#L18-L27

import Definitions.hex_be.hex_a4.Def_ReciprocityTheory_DualLattices_ExistsFamilyValuationDetEqOne
import Definitions.hex_92.hex_bd.Def_ReciprocityTheory_DualLattices_MemMapAugmentationIdealComapPullbackQuotient
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix Finset
open ReciprocityTheory ReciprocityTheory.PGsh ReciprocityTheory.PGsh.L2
variable {C : Type} [Field C] {R : Type} [CommRing R] [Algebra R C] {v : Valuation C NNReal}
variable {N : Type} [AddCommGroup N] [Fintype N] [DecidableEq N]

theorem ReciprocityTheory.PGsh.L2.pullbackQuotient_apply_out (K : AddSubgroup N) {h : N → C} (hinv : ∀ x (k : K), h (x + k) = h x) :
    pullQ (R := R) K (fun q => h q.out) = h := by sorry
