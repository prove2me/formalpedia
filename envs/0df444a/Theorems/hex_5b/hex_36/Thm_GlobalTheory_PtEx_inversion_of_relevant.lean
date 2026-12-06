-- Prove2me | Theorems.hex_5b.hex_36.Thm_GlobalTheory_PtEx_inversion_of_relevant
-- name    : GlobalTheory.PtEx.inversion_of_relevant
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T23:22:33.102685+00:00
-- url     : https://prove2.me/theorems/5b36362b-cf4f-5ee8-ac5e-fd8c761340ca
-- title:
--   Pt Ex: inversion of relevant
-- statement:
--   The Pt Ex construction uses the inversion of relevant property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/DetNeZeroOfSignature.lean#L292-L329
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/DetNeZeroOfSignature.lean#L292-L329

import Mathlib
import Definitions.hex_3f.hex_1e.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_GqPtOfNeZeroIff
import Definitions.hex_81.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsColReduced
import Definitions.hex_6e.hex_67.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DetNeZeroOfSignature
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Matrix GlobalTheory.SgAlg GlobalTheory.SgGlob GlobalTheory.IntTerm
open GlobalTheory GlobalTheory.PtEx
variable {E : Type} [Field E]
variable {σ : E →+* E} {n r : ℕ} {J : Matrix (Fin n) (Fin n) E} {T T' : E}
  {P P' : Matrix (Fin n) (Fin (r + 1)) E} {Z A A' : Matrix (Fin (r + 1)) (Fin (r + 1)) E}
variable [CharZero E]

theorem GlobalTheory.PtEx.inversion_of_relevant (hσ : ∀ x, σ (σ x) = x) (hJ : cT σ J = J) (hP : IsFrame σ J T P)
    (hP' : IsFrame σ J T' P') {w : Equiv.Perm (Fin (r + 1))} {d : Fin (r + 1) → E} (hd : ∀ a, d a ≠ 0)
    (eZ : Z = pairM σ J P' P) (hM : Z = Matrix.of fun a b => if a = w b then d b else 0) (hZ : Z.det ≠ 0)
    (hG : Gq σ T T' Z ≠ 0) (hR : Relevant σ J P P') {a b : Fin (r + 1)} (hab : a < b)
    (hw : (w a : ℕ) = w b + 1) : (b : ℕ) = a + 1 ∧ d a = -d b := by sorry
