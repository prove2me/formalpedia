-- Prove2me | Theorems.hex_6a.hex_c4.Thm_GlobalTheory_sumAlgEquiv_rename_inr_eq_C
-- name    : GlobalTheory.sumAlgEquiv_rename_inr_eq_C
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T12:41:51.253373+00:00
-- url     : https://prove2.me/theorems/6ac4bee9-3ca9-5c2c-a279-fb01bccfb452
-- title:
--   Global Theory: sum Alg Equiv rename inr eq C
-- statement:
--   The Global Theory construction uses the sum Alg Equiv rename inr eq C property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CoeffAllOnesSumAlgEquivMkDerivation.lean#L6-L11
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CoeffAllOnesSumAlgEquivMkDerivation.lean#L6-L11

import Mathlib
import Definitions.hex_b9.hex_33.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoeffAllOnesSumAlgEquivMkDerivation
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial
open GlobalTheory

theorem GlobalTheory.sumAlgEquiv_rename_inr_eq_C {σ : Type} {L : ℕ} (q : MvPolynomial σ ℂ) :
    MvPolynomial.sumAlgEquiv ℂ (Fin L) σ (MvPolynomial.rename Sum.inr q) = MvPolynomial.C q := by sorry
