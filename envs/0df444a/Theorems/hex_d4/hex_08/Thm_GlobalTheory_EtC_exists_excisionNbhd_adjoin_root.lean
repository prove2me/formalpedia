-- Prove2me | Theorems.hex_d4.hex_08.Thm_GlobalTheory_EtC_exists_excisionNbhd_adjoin_root
-- name    : GlobalTheory.EtC.exists_excisionNbhd_adjoin_root
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T12:17:37.657597+00:00
-- url     : https://prove2.me/theorems/d408cc65-b3b6-4812-8dbf-400b4e3d0528
-- title:
--   Et C: exists excision Nbhd adjoin root
-- statement:
--   The Et C construction uses the exists excision Nbhd adjoin root property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsExcisionNbhdAdjoinRoot.lean#L7-L101
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsExcisionNbhdAdjoinRoot.lean#L7-L101

import Mathlib
import Definitions.hex_4c.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsExcisionNbhdSelf
import Definitions.hex_4d.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsExcisionNbhdAdjoinRoot
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.EtC Polynomial
open GlobalTheory GlobalTheory.EtC

theorem GlobalTheory.EtC.exists_excisionNbhd_adjoin_root : ∀ (A : Type) [CommRing A] (h : A) (q : ℕ), IsUnit (q : A) →
    ∀ ε r : A, IsUnit ε → ε - r ^ q ∈ Ideal.span {h} → ∃ (A' : Type) (_ : CommRing A') (_ : Algebra A A'),
      IsExcisionNbhd A A' h ∧ ∃ x : A', algebraMap A A' ε = x ^ q := by sorry
