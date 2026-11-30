-- Prove2me | Theorems.hex_79.hex_28.Thm_GlobalTheory_StrictHensel_henselian_of_sections
-- name    : GlobalTheory.StrictHensel.henselian_of_sections
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T12:30:44.008976+00:00
-- url     : https://prove2.me/theorems/7928c9d7-f5b4-538c-8593-208d0526298c
-- title:
--   Strict Hensel: henselian of sections
-- statement:
--   The Strict Hensel construction uses the henselian of sections property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/StrictlyHenselianIff.lean#L7-L36
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/StrictlyHenselianIff.lean#L7-L36

import Mathlib
import Definitions.hex_e1.hex_92.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BijectiveResidueCompEtaleHenselianStatement
import Definitions.hex_27.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StrictlyHenselianIff
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing Polynomial
open GlobalTheory GlobalTheory.StrictHensel

theorem GlobalTheory.StrictHensel.henselian_of_sections {R : Type} [CommRing R] [IsLocalRing R]
    (H : ∀ (A : Type) [CommRing A] [Algebra R A] [Algebra.Etale R A] (q : Ideal A) [q.IsPrime],
      q.comap (algebraMap R A) = maximalIdeal R →
        ∃ s : A →ₐ[R] R, (maximalIdeal R).comap s.toRingHom = q) :
    HenselianLocalRing R := by sorry
