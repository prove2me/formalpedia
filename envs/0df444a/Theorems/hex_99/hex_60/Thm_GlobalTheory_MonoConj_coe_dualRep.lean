-- Prove2me | Theorems.hex_99.hex_60.Thm_GlobalTheory_MonoConj_coe_dualRep
-- name    : GlobalTheory.MonoConj.coe_dualRep
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T01:05:38.471504+00:00
-- url     : https://prove2.me/theorems/996067d8-9989-5332-81ac-6a36fbfcb577
-- title:
--   Mono Conj: coe dual Rep
-- statement:
--   The Mono Conj construction uses the coe dual Rep property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/CoeDualRep.lean#L21-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/CoeDualRep.lean#L21-L23

import Mathlib
import Definitions.hex_55.hex_56.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CoeDualRep
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.MonoConj

theorem GlobalTheory.MonoConj.coe_dualRep {Γ k : Type} [Group Γ] [CommRing k] {a : ℕ} (r : Γ →* GL (Fin a) k) (g : Γ) :
    ((dualRep r g : GL (Fin a) k) : Matrix (Fin a) (Fin a) k) =
      ((r g⁻¹ : GL (Fin a) k) : Matrix (Fin a) (Fin a) k).transpose := by sorry
