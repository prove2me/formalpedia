-- Prove2me | Theorems.hex_49.hex_53.Thm_GlobalTheory_T_exists_etale_section_iff_henselian_and_isSepClosed
-- name    : GlobalTheory.T.exists_etale_section_iff_henselian_and_isSepClosed
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T01:33:11.298259+00:00
-- url     : https://prove2.me/theorems/495352df-478b-490d-a5c5-e0966feba6a6
-- title:
--   T: exists etale section iff henselian and is Sep Closed
-- statement:
--   The T construction uses the exists etale section iff henselian and is Sep Closed property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/StrictlyHenselianIffStatement.lean#L6-L7
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/StrictlyHenselianIffStatement.lean#L6-L7

import Mathlib
import Definitions.hex_27.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StrictlyHenselianIff
import Mathlib
import Definitions.hex_83.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StrictlyHenselianIffStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.exists_etale_section_iff_henselian_and_isSepClosed : ∀ (R : Type) [CommRing R] [IsLocalRing R], (∀ (A : Type) [CommRing A] [Algebra R A] [Algebra.Etale R A] (q : Ideal A) [q.IsPrime], q.comap (algebraMap R A) = maximalIdeal R → ∃ s : A →ₐ[R] R, (maximalIdeal R).comap s.toRingHom = q) ↔ (HenselianLocalRing R ∧ IsSepClosed (ResidueField R)) := by sorry
