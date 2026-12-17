-- Prove2me | Theorems.hex_65.hex_8d.Thm_GlobalTheory_T_exists_coordinate_polynomial_sub_mem_maximalIdeal_pow
-- name    : GlobalTheory.T.exists_coordinate_polynomial_sub_mem_maximalIdeal_pow
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T13:06:02.937725+00:00
-- url     : https://prove2.me/theorems/658d6ec9-b0d3-5e0c-a046-f9a37ecdad04
-- title:
--   T: exists coordinate polynomial sub mem maximal Ideal pow
-- statement:
--   The T construction uses the exists coordinate polynomial sub mem maximal Ideal pow property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsCoordinatePolynomialSubMemMaximalIdealPowStatement.lean#L8-L9
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsCoordinatePolynomialSubMemMaximalIdealPowStatement.lean#L8-L9

import Mathlib
import Definitions.hex_63.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCoordinatePolynomialSubMemMaximalIdealPow
import Mathlib
import Definitions.hex_56.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntDerApply
import Definitions.hex_e5.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EqZeroOfForallMemFilt
import Definitions.hex_fc.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCoordinatePolynomialSubMemMaximalIdealPowStatement
import Theorems.hex_f6.hex_ff.Thm_GlobalTheory_DiffVanish_map
import Theorems.hex_3e.hex_6b.Thm_GlobalTheory_EvenTriv_Compat_ev
import Theorems.hex_46.hex_48.Thm_GlobalTheory_IsBicharacter_map
import Theorems.hex_1d.hex_5e.Thm_GlobalTheory_SS_OrdProd_InSpan_closure
import Theorems.hex_37.hex_64.Thm_GlobalTheory_SegreCoord_RankOne_map
import Theorems.hex_60.hex_32.Thm_GlobalTheory_Specialise_Specializes_map
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing GlobalTheory.FormalOrigin GlobalTheory.FormalOrigin.Extend
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.exists_coordinate_polynomial_sub_mem_maximalIdeal_pow : ∀ (R A : Type) [CommRing R] [IsLocalRing R] [CommRing A] [IsLocalRing A] (inc : R →+* A) (ev : A →+* R), (∀ r, ev (inc r) = r) → ∀ (n : ℕ) (z : Fin n → A), maximalIdeal A = (maximalIdeal R).map inc ⊔ Ideal.span (Set.range z) → ∀ (k : ℕ) (f : A), ∃ p ∈ Subring.closure (Set.range inc ∪ Set.range z), f - p ∈ maximalIdeal A ^ k := by sorry
