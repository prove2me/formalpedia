-- Prove2me | Theorems.hex_7d.hex_ba.Thm_GlobalTheory_CoefficientMembership_aeval_mem
-- name    : GlobalTheory.CoefficientMembership.aeval_mem
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T12:54:42.061536+00:00
-- url     : https://prove2.me/theorems/7dba8066-c2e2-5158-8c0c-ac77defcfcd4
-- title:
--   Coefficient Membership: aeval mem
-- statement:
--   The Coefficient Membership construction uses the aeval mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/CoeffZeroSmulMemMap.lean#L5-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/CoeffZeroSmulMemMap.lean#L5-L22

import Mathlib
import Definitions.hex_2a.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CoeffZeroSmulMemMap
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.CoefficientMembership

theorem GlobalTheory.CoefficientMembership.aeval_mem {O V : Type} [CommRing O] [AddCommGroup V] [Module O V] (T : Module.End O V)
    (Z : Submodule O V) (hZ : ∀ z ∈ Z, T z ∈ Z) (q : Polynomial O) :
    ∀ w ∈ Z, (Polynomial.aeval T q) w ∈ Z := by sorry
