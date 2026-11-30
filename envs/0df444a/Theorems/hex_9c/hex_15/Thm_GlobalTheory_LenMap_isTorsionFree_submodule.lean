-- Prove2me | Theorems.hex_9c.hex_15.Thm_GlobalTheory_LenMap_isTorsionFree_submodule
-- name    : GlobalTheory.LenMap.isTorsionFree_submodule
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T10:38:09.41412+00:00
-- url     : https://prove2.me/theorems/9c15b010-1c42-55d7-a189-983f1f280674
-- title:
--   Len Map: is Torsion Free submodule
-- statement:
--   The Len Map construction uses the is Torsion Free submodule property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HasLatticeRelativeLengthMapIff.lean#L9-L18
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HasLatticeRelativeLengthMapIff.lean#L9-L18

import Mathlib
import Definitions.hex_7d.hex_fa.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_MultiplicationKernelIdentity
import Definitions.hex_74.hex_71.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PreEig
import Definitions.hex_3c.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_IsSaturatedSubmoduleIffExistsIsComplOfValuationR
import Definitions.hex_e7.hex_71.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HasLatticeRelativeLengthMapIff
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.IndefiniteRowSideFullHecke.MultiplicationKernelIdentity GlobalTheory.HermitianPreEigenvalues Polynomial Module
open GlobalTheory GlobalTheory.LenMap

theorem GlobalTheory.LenMap.isTorsionFree_submodule {R : Type*} [CommRing R] [IsDomain R] {M : Type*} [AddCommGroup M]
    [Module R M] (h : ∀ (c : R) (x : M), c ≠ 0 → c • x = 0 → x = 0) (N : Submodule R M) :
    Module.IsTorsionFree R N := by sorry
