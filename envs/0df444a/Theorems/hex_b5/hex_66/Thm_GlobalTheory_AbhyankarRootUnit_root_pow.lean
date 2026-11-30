-- Prove2me | Theorems.hex_b5.hex_66.Thm_GlobalTheory_AbhyankarRootUnit_root_pow
-- name    : GlobalTheory.AbhyankarRootUnit.root_pow
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T12:16:14.093916+00:00
-- url     : https://prove2.me/theorems/b5666a7d-9d8e-49be-bb64-ac39ab7423e7
-- title:
--   Abhyankar Root Unit: root pow
-- statement:
--   The Abhyankar Root Unit construction uses the root pow property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AbhyankarRootMemMaximalIdealNonZeroDivisors.lean#L21-L27
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AbhyankarRootMemMaximalIdealNonZeroDivisors.lean#L21-L27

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

theorem GlobalTheory.AbhyankarRootUnit.root_pow (S : Type) [CommRing S] (π : S) (e : ℕ) :
    AdjoinRoot.root (Polynomial.X ^ e - Polynomial.C π : Polynomial S) ^ e =
      algebraMap S (AdjoinRoot (Polynomial.X ^ e - Polynomial.C π : Polynomial S)) π := by sorry
