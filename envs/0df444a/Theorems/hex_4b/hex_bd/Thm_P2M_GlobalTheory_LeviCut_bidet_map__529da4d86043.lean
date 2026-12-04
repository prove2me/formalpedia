-- Prove2me | Theorems.hex_4b.hex_bd.Thm_P2M_GlobalTheory_LeviCut_bidet_map__529da4d86043
-- name    : P2M_GlobalTheory_LeviCut_bidet_map__529da4d86043
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T21:48:23.565816+00:00
-- url     : https://prove2.me/theorems/4bbde2d1-af8f-5426-8985-8541a0115f78
-- title:
--   P2 M Global Theory Levi Cut bidet map  529da4d86043: P2 M Global Theory Levi Cut bidet map  529da4d86043
-- statement:
--   The P2 M Global Theory Levi Cut bidet map  529da4d86043 construction uses the P2 M Global Theory Levi Cut bidet map  529da4d86043 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DualWeylRestrictionLatticeTensorOfSubstitutionSt.lean#L40-L49
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DualWeylRestrictionLatticeTensorOfSubstitutionSt.lean#L40-L49

import Mathlib
import Definitions.hex_c9.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NablaSchur
import Definitions.hex_c3.hex_5a.Def_Formalism_GradedWeylDivisibility_DualWeylDominanceOf
import Definitions.hex_aa.hex_9f.Def_Formalism_GradedWeylDivisibility_FinalC
import Definitions.hex_fb.hex_57.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DualWeylRestrictionLatticeTensorOfSubstitutionSt
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Formalism.GradedWeylDivisibility TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.LeviCut

theorem P2M_GlobalTheory_LeviCut_bidet_map__529da4d86043 {R S : Type} [CommRing R] [CommRing S] (φ : R →+* S) {r n K : ℕ} (sz : Fin K → ℕ)
    (hsz : ∀ k, sz k ≤ n) (I : ∀ k, Fin (sz k) → Fin r) :
    map φ (bideterminant R sz hsz I) = bideterminant S sz hsz I := by sorry

alias «GlobalTheory».«LeviCut».«bidet_map'» := P2M_GlobalTheory_LeviCut_bidet_map__529da4d86043
