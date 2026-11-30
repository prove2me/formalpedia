-- Prove2me | Theorems.hex_ab.hex_7c.Thm_LateralTheory_E_NoetherianChartOverlapFiniteComplement_pow_inv_mul_pow
-- name    : LateralTheory.E.NoetherianChartOverlapFiniteComplement.pow_inv_mul_pow
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T20:08:04.953465+00:00
-- url     : https://prove2.me/theorems/ab7c1269-7b8c-5040-ad24-284fa58134cf
-- title:
--   Noetherian Chart Overlap Finite Complement: pow inv mul pow
-- statement:
--   The Noetherian Chart Overlap Finite Complement construction uses the pow inv mul pow property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/H1FiniteCoefficients.lean#L33-L44
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/H1FiniteCoefficients.lean#L33-L44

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

theorem LateralTheory.E.NoetherianChartOverlapFiniteComplement.pow_inv_mul_pow (t : K) (ht : t ≠ 0) (n j : ℕ) :
    (n ≤ j ∧ t⁻¹ ^ n * t ^ j = t ^ (j - n)) ∨ (j < n ∧ t⁻¹ ^ n * t ^ j = t⁻¹ ^ (n - j)) := by sorry
