-- Prove2me | Theorems.hex_9c.hex_1d.Thm_GlobalTheory_PDiv_pow_mem_frobKerIdeal
-- name    : GlobalTheory.PDiv.pow_mem_frobKerIdeal
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-17T22:35:03.733614+00:00
-- url     : https://prove2.me/theorems/9c1dc481-d577-504c-9339-a0c034577dcb
-- title:
--   PDiv: pow mem frob Ker Ideal
-- statement:
--   The PDiv construction uses the pow mem frob Ker Ideal property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FrobKerIdealLeAugIdeal.lean#L16-L18
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FrobKerIdealLeAugIdeal.lean#L16-L18

import Mathlib
import Definitions.hex_3a.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorsMulVal
import Definitions.hex_f6.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FrobTwistBaseChangeHomApp
import Definitions.hex_d9.hex_84.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FrobKerIdealLeAugIdeal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open Coalgebra Bialgebra
open GlobalTheory GlobalTheory.PDiv

theorem GlobalTheory.PDiv.pow_mem_frobKerIdeal {p : ℕ} {R H : Type} [CommRing R] [CommRing H] [Bialgebra R H] {a : H}
    (ha : a ∈ augIdeal R H) : a ^ p ∈ frobKerIdeal p R H := by sorry
