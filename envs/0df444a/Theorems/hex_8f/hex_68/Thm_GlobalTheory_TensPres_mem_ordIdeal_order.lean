-- Prove2me | Theorems.hex_8f.hex_68.Thm_GlobalTheory_TensPres_mem_ordIdeal_order
-- name    : GlobalTheory.TensPres.mem_ordIdeal_order
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-18T00:44:18.446614+00:00
-- url     : https://prove2.me/theorems/8f6897ea-0dcb-587b-ba84-30b5a1e5f049
-- title:
--   Tens Pres: mem ord Ideal order
-- statement:
--   The Tens Pres construction uses the mem ord Ideal order property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PowerSeriesPresentationUpToOrderTensorProduct.lean#L24-L25
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PowerSeriesPresentationUpToOrderTensorProduct.lean#L24-L25

import Mathlib
import Definitions.hex_d9.hex_7a.Def_Development_AbelianVarietyTheory_Definitions_Divisors_WittOnFalse
import Definitions.hex_a7.hex_46.Def_Development_AbelianVarietyTheory_Definitions_Divisors_FormalCoboundarySmul
import Definitions.hex_d9.hex_84.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FrobKerIdealLeAugIdeal
import Definitions.hex_bc.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PowerSeriesEvalAtNilpotentXEqCoordinateStatement
import Definitions.hex_15.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MvPowerSeriesAlgHomExtOfIsNilpotentXStatement
import Definitions.hex_bb.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NilpotentEvalCommutesSubstAndAlgebraMapStatement
import Definitions.hex_85.hex_be.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PowerSeriesPresentationUpToOrderTensorProduct
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory TensorProduct MvPowerSeries GlobalTheory GlobalTheory.PDiv GlobalTheory.PDivGroup GlobalTheory.Katz
open GlobalTheory GlobalTheory.TensPres
variable {k : Type} [CommRing k]

theorem GlobalTheory.TensPres.mem_ordIdeal_order {ρ : Type} {N : ℕ} {f : MvPowerSeries ρ k} :
    f ∈ ordIdeal (k := k) ρ N ↔ (N : ℕ∞) ≤ f.order := by sorry
