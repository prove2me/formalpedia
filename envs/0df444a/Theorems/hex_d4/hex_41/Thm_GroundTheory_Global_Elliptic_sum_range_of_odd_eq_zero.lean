-- Prove2me | Theorems.hex_d4.hex_41.Thm_GroundTheory_Global_Elliptic_sum_range_of_odd_eq_zero
-- name    : GroundTheory.Global.Elliptic.sum_range_of_odd_eq_zero
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-25T07:48:46.656156+00:00
-- url     : https://prove2.me/theorems/d4415b51-b63e-573d-af39-b7024525dcf2
-- title:
--   Elliptic: sum range of odd eq zero
-- statement:
--   The Elliptic construction uses the sum range of odd eq zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/ComplexMultiplication/UniformizationEisenstein.lean#L173-L180
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/ComplexMultiplication/UniformizationEisenstein.lean#L173-L180

import Mathlib
import Definitions.hex_7b.hex_fa.Def_GroundTheory_GlobalFields_ComplexMultiplication_EllipticFunctions
import Definitions.hex_1d.hex_92.Def_GroundTheory_GlobalFields_ComplexMultiplication_EllipticRational
import Definitions.hex_db.hex_99.Def_GroundTheory_GlobalFields_ComplexMultiplication_Uniformization
import Definitions.hex_5f.hex_08.Def_GroundTheory_GlobalFields_ComplexMultiplication_UniformizationAddition
import Definitions.hex_c3.hex_ef.Def_GroundTheory_GlobalFields_ComplexMultiplication_UniformizationEisenstein
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
open Complex Filter Topology Set
open scoped PeriodPair Nat
noncomputable section
open GroundTheory GroundTheory.Global
open GroundTheory.Global.Elliptic
variable {L : PeriodPair}

theorem GroundTheory.Global.Elliptic.sum_range_of_odd_eq_zero {f : ℕ → ℂ} (hf : ∀ i, f (2 * i + 1) = 0) (N : ℕ) :
    ∑ j ∈ Finset.range (2 * N + 1), f j = ∑ i ∈ Finset.range (N + 1), f (2 * i) := by sorry
