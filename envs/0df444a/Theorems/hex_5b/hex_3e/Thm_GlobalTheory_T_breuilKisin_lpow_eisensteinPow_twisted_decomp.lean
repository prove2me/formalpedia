-- Prove2me | Theorems.hex_5b.hex_3e.Thm_GlobalTheory_T_breuilKisin_lpow_eisensteinPow_twisted_decomp
-- name    : GlobalTheory.T.breuilKisin_lpow_eisensteinPow_twisted_decomp
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T02:18:30.954451+00:00
-- url     : https://prove2.me/theorems/5b3eb66e-4205-5d80-b6d5-4e910b9ce9d0
-- title:
--   T: breuil Kisin lpow eisenstein Pow twisted decomp
-- statement:
--   The T construction uses the breuil Kisin lpow eisenstein Pow twisted decomp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/BreuilKisinLpowEisensteinPowTwistedDecompStatement.lean#L6-L7
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/BreuilKisinLpowEisensteinPowTwistedDecompStatement.lean#L6-L7

import Mathlib
import Definitions.hex_e0.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_BreuilKisinLpowEisensteinPowTwistedDecomp
import Definitions.hex_39.hex_4b.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ExistsAlgebraMapEqRoot
import Definitions.hex_d9.hex_14.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_BreuilKisinLpowEisensteinPowTwistedDecompStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PowerSeries GlobalTheory.BK
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.breuilKisin_lpow_eisensteinPow_twisted_decomp : ∀ (O K : Type) [CommRing O] [NormedField K] [IsUltrametricDist K] [CompleteSpace K] [Algebra O K] [IsUnitBall O K] (l e a : ℕ) (ι : Type) [Fintype ι] [DecidableEq ι] [Fact l.Prime] [NormedAlgebra ℚ_[l] K] [NeZero e] [NeZero a] [TameDescentExponentData K l e a] (η H : ℕ) (D : BKDat O K l e a ι η H) (c : ℕ), 1 ≤ η → η < H → 14 * H < l → 10 * H + 2 ≤ l → ∀ y' ∈ D.Y', ∀ m ∈ D.Minv, (l : K) ^ c • D.zeta (D.phi m) ∈ D.MM → ∃ p ∈ D.L, ∃ f ∈ D.FilMM (10 * H), Ezpow K l e (-(2 * H : ℤ)) • f ∈ D.Man ∧ (l : K) ^ c • (E K l e ^ (2 * H) • (E K l e • D.zeta (y' + D.phi m) - D.EN (y' + D.phi m))) = p + ((l : K) ^ (3 * H))⁻¹ • f := by sorry
