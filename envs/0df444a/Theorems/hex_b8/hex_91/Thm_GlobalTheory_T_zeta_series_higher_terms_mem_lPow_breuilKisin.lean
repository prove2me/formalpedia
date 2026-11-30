-- Prove2me | Theorems.hex_b8.hex_91.Thm_GlobalTheory_T_zeta_series_higher_terms_mem_lPow_breuilKisin
-- name    : GlobalTheory.T.zeta_series_higher_terms_mem_lPow_breuilKisin
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T02:57:25.820961+00:00
-- url     : https://prove2.me/theorems/b8914f88-eaee-460a-bb5a-b4b43144f2a0
-- title:
--   T: zeta series higher terms mem l Pow breuil Kisin
-- statement:
--   The T construction uses the zeta series higher terms mem l Pow breuil Kisin property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ZetaSeriesHigherTermsMemLPowBreuilKisinStatement.lean#L6-L7
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ZetaSeriesHigherTermsMemLPowBreuilKisinStatement.lean#L6-L7

import Mathlib
import Definitions.hex_fc.hex_06.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ZetaSeriesHigherTermsMemLPowBreuilKisin
import Definitions.hex_39.hex_4b.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ExistsAlgebraMapEqRoot
import Definitions.hex_86.hex_46.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ZetaSeriesHigherTermsMemLPowBreuilKisinStatement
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

theorem GlobalTheory.T.zeta_series_higher_terms_mem_lPow_breuilKisin : ∀ (O K : Type) [CommRing O] [NormedField K] [IsUltrametricDist K] [CompleteSpace K] [Algebra O K] [IsUnitBall O K] (l e a : ℕ) (ι : Type) [Fintype ι] [DecidableEq ι] [Fact l.Prime] [NormedAlgebra ℚ_[l] K] [NeZero e] [NeZero a] [TameDescentExponentData K l e a] (η H : ℕ) (D : BKDat O K l e a ι η H), ∀ (y₀ : Vec K a ι), 1 ≤ η → η < H → 14 * H < l → E K l e ^ η • y₀ ∈ D.M → ∃ r ∈ D.MM, D.zeta ((X : K⟦X⟧) ^ e • y₀) + D.lphi (D.conn ((X : K⟦X⟧) ^ e • y₀)) = (l : K) ^ (l - 14 * H) • r := by sorry
