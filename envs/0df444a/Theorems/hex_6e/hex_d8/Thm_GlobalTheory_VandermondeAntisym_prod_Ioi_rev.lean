-- Prove2me | Theorems.hex_6e.hex_d8.Thm_GlobalTheory_VandermondeAntisym_prod_Ioi_rev
-- name    : GlobalTheory.VandermondeAntisym.prod_Ioi_rev
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T12:04:18.914175+00:00
-- url     : https://prove2.me/theorems/6ed813a7-b4ca-56e9-b238-f4174193ed58
-- title:
--   Vandermonde Antisym: prod Ioi rev
-- statement:
--   The Vandermonde Antisym construction uses the prod Ioi rev property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ProdIoiSubEqAntisymmMonomial.lean#L6-L13
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ProdIoiSubEqAntisymmMonomial.lean#L6-L13

import Mathlib
import Definitions.hex_50.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ProdIoiSubEqAntisymmMonomial
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial
open GlobalTheory GlobalTheory.VandermondeAntisym

theorem GlobalTheory.VandermondeAntisym.prod_Ioi_rev {R : Type*} [CommMonoid R] {n : ℕ} (f : Fin n → Fin n → R) :
    (∏ i : Fin n, ∏ j ∈ Finset.Ioi i, f (Fin.rev j) (Fin.rev i)) = ∏ i : Fin n, ∏ j ∈ Finset.Ioi i, f i j := by sorry
