-- Prove2me | Theorems.hex_74.hex_46.Thm_GlobalTheory_StrictHensel_isSepClosed_of_sections
-- name    : GlobalTheory.StrictHensel.isSepClosed_of_sections
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T12:32:09.150824+00:00
-- url     : https://prove2.me/theorems/74463c67-8d03-5bf1-8a55-8a9baaa3b01b
-- title:
--   Strict Hensel: is Sep Closed of sections
-- statement:
--   The Strict Hensel construction uses the is Sep Closed of sections property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/StrictlyHenselianIff.lean#L38-L72
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/StrictlyHenselianIff.lean#L38-L72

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

theorem GlobalTheory.StrictHensel.isSepClosed_of_sections {R : Type} [CommRing R] [IsLocalRing R]
    (H : ∀ (A : Type) [CommRing A] [Algebra R A] [Algebra.Etale R A] (q : Ideal A) [q.IsPrime],
      q.comap (algebraMap R A) = maximalIdeal R →
        ∃ s : A →ₐ[R] R, (maximalIdeal R).comap s.toRingHom = q) :
    IsSepClosed (ResidueField R) := by sorry
