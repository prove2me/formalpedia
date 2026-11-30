-- Prove2me | Theorems.hex_7f.hex_e8.Thm_LateralTheory_E_NoetherianChartOverlapFiniteComplement_exists_pow_mul_mem
-- name    : LateralTheory.E.NoetherianChartOverlapFiniteComplement.exists_pow_mul_mem
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T20:08:05.800756+00:00
-- url     : https://prove2.me/theorems/7fe83bce-bdb1-52d7-b120-df6af45a5aca
-- title:
--   Noetherian Chart Overlap Finite Complement: exists pow mul mem
-- statement:
--   The Noetherian Chart Overlap Finite Complement construction uses the exists pow mul mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/H1FiniteCoefficients.lean#L10-L31
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/H1FiniteCoefficients.lean#L10-L31

import Definitions.hex_e5.hex_9b.Def_Development_EtaleCohomology_EtaleSheaves_NoetherianLocalChartOverlapFiniteComplement
import Definitions.hex_b8.hex_e5.Def_Development_EtaleCohomology_EtaleSheaves_H1FiniteCoefficients
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open LateralTheory.E.StandardEtaleChartsIdempotentGluing
open LateralTheory LateralTheory.E LateralTheory.E.NoetherianChartOverlapFiniteComplement
variable {A K : Type} [CommRing A] [Field K] [Algebra A K]

theorem LateralTheory.E.NoetherianChartOverlapFiniteComplement.exists_pow_mul_mem (S : Subalgebra A K) (u : K) (hu : u ≠ 0) (hv : u⁻¹ ∈ S) {x : K}
    (hx : x ∈ Algebra.adjoin A ((S : Set K) ∪ {u})) : ∃ n : ℕ, u⁻¹ ^ n * x ∈ S := by sorry
