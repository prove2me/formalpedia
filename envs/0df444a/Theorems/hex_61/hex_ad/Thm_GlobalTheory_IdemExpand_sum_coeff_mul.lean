-- Prove2me | Theorems.hex_61.hex_ad.Thm_GlobalTheory_IdemExpand_sum_coeff_mul
-- name    : GlobalTheory.IdemExpand.sum_coeff_mul
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T10:40:08.366931+00:00
-- url     : https://prove2.me/theorems/61adfc19-fc6a-463e-adc8-8e24e9f2f22c
-- title:
--   Idem Expand: sum coeff mul
-- statement:
--   The Idem Expand construction uses the sum coeff mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/CentralIdempotentEqSumCharacterIdempotents.lean#L16-L27
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/CentralIdempotentEqSumCharacterIdempotents.lean#L16-L27

import Mathlib
import Definitions.hex_57.hex_fa.Def_Formalism_LocalToGlobal_Columns_GoodXgFin
import Definitions.hex_84.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CentralIdempotentEqSumCharacterIdempotents
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.L2.DIV
open GlobalTheory GlobalTheory.IdemExpand

theorem GlobalTheory.IdemExpand.sum_coeff_mul {G : Type} [Group G] [Fintype G] (x y : MonoidAlgebra ℂ G) (ψ : G → ℂ) :
    ∑ g, (x * y).coeff g * ψ g = ∑ b, y.coeff b * ∑ a, x.coeff a * ψ (a * b) := by sorry
