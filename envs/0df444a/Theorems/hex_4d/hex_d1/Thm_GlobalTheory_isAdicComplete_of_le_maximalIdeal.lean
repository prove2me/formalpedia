-- Prove2me | Theorems.hex_4d.hex_d1.Thm_GlobalTheory_isAdicComplete_of_le_maximalIdeal
-- name    : GlobalTheory.isAdicComplete_of_le_maximalIdeal
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T12:28:24.67635+00:00
-- url     : https://prove2.me/theorems/4dd142e3-7196-5f61-b423-bc7fcb7bdd9b
-- title:
--   Global Theory: is Adic Complete of le maximal Ideal
-- statement:
--   The Global Theory construction uses the is Adic Complete of le maximal Ideal property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsAdicCompleteOfLeMaximalIdeal.lean#L8-L13
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsAdicCompleteOfLeMaximalIdeal.lean#L8-L13

import Mathlib
import Definitions.hex_e0.hex_9b.Def_ReciprocityTheory_CommutativeAlgebra_CohenMacaulay_ModDepthGE
import Definitions.hex_c3.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsAdicCompleteOfLeOfIsNoetherianRing
import Definitions.hex_fb.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsAdicCompleteOfLeMaximalIdeal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing
open GlobalTheory

theorem GlobalTheory.isAdicComplete_of_le_maximalIdeal :
    ∀ (R : Type) [CommRing R] [IsLocalRing R] [IsNoetherianRing R],
      IsAdicComplete (maximalIdeal R) R → ∀ (I : Ideal R), I ≤ maximalIdeal R →
        IsAdicComplete I R := by sorry
