-- Prove2me | Theorems.hex_80.hex_08.Thm_GlobalTheory_AbhyankarRootUnit_root_not_isUnit
-- name    : GlobalTheory.AbhyankarRootUnit.root_not_isUnit
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T12:15:41.413334+00:00
-- url     : https://prove2.me/theorems/800856bc-0466-413b-a799-1eddc1707a5d
-- title:
--   Abhyankar Root Unit: root not is Unit
-- statement:
--   The Abhyankar Root Unit construction uses the root not is Unit property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AbhyankarRootMemMaximalIdealNonZeroDivisors.lean#L9-L19
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AbhyankarRootMemMaximalIdealNonZeroDivisors.lean#L9-L19

import Mathlib
import Definitions.hex_29.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocHomAlgebraMap
import Definitions.hex_55.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AbhyankarRootMemMaximalIdealNonZeroDivisors
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing
open GlobalTheory GlobalTheory.AbhyankarRootUnit
open scoped TensorProduct

theorem GlobalTheory.AbhyankarRootUnit.root_not_isUnit (S : Type) [CommRing S] [IsLocalRing S] (π : S)
    (hπ : π ∈ maximalIdeal S) (e : ℕ) (he : 0 < e) :
    ¬ IsUnit (AdjoinRoot.root (Polynomial.X ^ e - Polynomial.C π : Polynomial S)) := by sorry
