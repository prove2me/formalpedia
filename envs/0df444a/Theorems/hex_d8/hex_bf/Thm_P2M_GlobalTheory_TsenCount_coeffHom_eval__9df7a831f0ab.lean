-- Prove2me | Theorems.hex_d8.hex_bf.Thm_P2M_GlobalTheory_TsenCount_coeffHom_eval__9df7a831f0ab
-- name    : P2M_GlobalTheory_TsenCount_coeffHom_eval__9df7a831f0ab
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T13:41:33.03671+00:00
-- url     : https://prove2.me/theorems/d8bf2b60-92c8-41cb-a904-4e381016c2f3
-- title:
--   P2 M Global Theory Tsen Count coeff Hom eval  9df7a831f0ab: P2 M Global Theory Tsen Count coeff Hom eval  9df7a831f0ab
-- statement:
--   The P2 M Global Theory Tsen Count coeff Hom eval  9df7a831f0ab construction uses the P2 M Global Theory Tsen Count coeff Hom eval  9df7a831f0ab property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsNonzeroZeroFormPolynomialIsAlgClosed.lean#L52-L59
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsNonzeroZeroFormPolynomialIsAlgClosed.lean#L52-L59

import Mathlib
import Definitions.hex_36.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsNeZeroCommonZeroOfIsHomogeneousStatement
import Definitions.hex_8e.hex_24.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsNonzeroZeroFormPolynomialIsAlgClosed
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
open GlobalTheory.TsenCount
open Polynomial
variable {σ k : Type} [CommRing k]

theorem P2M_GlobalTheory_TsenCount_coeffHom_eval__9df7a831f0ab {n d : ℕ} {f : MvPolynomial (Fin n) k[X]} (hf : f.IsHomogeneous d)
    (y : Fin n → (MvPolynomial σ k)[X]) (hy : ∀ i, CoeffHom 1 (y i)) :
    CoeffHom d (MvPolynomial.eval₂ (mapRingHom (MvPolynomial.C : k →+* MvPolynomial σ k)) y f) := by sorry

alias «GlobalTheory».«TsenCount».«coeffHom_eval₂» := P2M_GlobalTheory_TsenCount_coeffHom_eval__9df7a831f0ab
