-- Prove2me | Theorems.hex_d8.hex_d6.Thm_GlobalTheory_PowerSumPoly_exists_intPoly_psum_eq
-- name    : GlobalTheory.PowerSumPoly.exists_intPoly_psum_eq
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T12:01:34.777894+00:00
-- url     : https://prove2.me/theorems/d8d633c5-9083-4e4d-8420-cf75ae2d4054
-- title:
--   Power Sum Poly: exists int Poly psum eq
-- statement:
--   The Power Sum Poly construction uses the exists int Poly psum eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/ExistsIntPolyEsymmEqPowerSumMultiset.lean#L8-L37
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/ExistsIntPolyEsymmEqPowerSumMultiset.lean#L8-L37

import Mathlib
import Definitions.hex_3a.hex_ae.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_PolyApproxZeroPadic
import Definitions.hex_ed.hex_19.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsIntPolyEsymmEqPowerSumMultiset
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.Cong
open GlobalTheory GlobalTheory.PowerSumPoly
open MvPolynomial

theorem GlobalTheory.PowerSumPoly.exists_intPoly_psum_eq : ∀ a n : ℕ, 1 ≤ n → ∃ P : MvPolynomial (Fin (a + 1)) ℤ, ∀ s : Multiset ℂ,
    Multiset.card s = a → MvPolynomial.aeval (fun j : Fin (a + 1) => s.esymm j) P = (s.map (· ^ n)).sum := by sorry
