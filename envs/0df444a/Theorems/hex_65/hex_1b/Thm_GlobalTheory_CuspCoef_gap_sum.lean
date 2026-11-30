-- Prove2me | Theorems.hex_65.hex_1b.Thm_GlobalTheory_CuspCoef_gap_sum
-- name    : GlobalTheory.CuspCoef.gap_sum
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T22:36:27.534132+00:00
-- url     : https://prove2.me/theorems/651b3674-bd92-5038-867e-db058f51c49c
-- title:
--   Cusp Coef: gap sum
-- statement:
--   The Cusp Coef construction uses the gap sum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/IsSupercuspidalOfIsCuspidal.lean#L158-L173
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/IsSupercuspidalOfIsCuspidal.lean#L158-L173

import Mathlib
import Definitions.hex_c6.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_CartanAntitone
import Definitions.hex_11.hex_78.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SubsingletonJacquetOfPerm
import Definitions.hex_ee.hex_01.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_CentralExponentBoundOver
import Definitions.hex_d7.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_UnitaryAdmissibleMatrixCoefficient
import Definitions.hex_a4.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsSupercuspidalOfIsCuspidal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil ValuativeRel Filter Topology
noncomputable section
open GlobalTheory GlobalTheory.CuspCoef
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]

theorem GlobalTheory.CuspCoef.gap_sum {N : ℕ} (M : ℕ) (ν : Fin N → ℤ)
    (hg : ∀ (r : ℕ) (h0 : 0 < r) (h1 : r < N), ν ⟨r - 1, by omega⟩ - ν ⟨r, h1⟩ < M) :
    ∀ (d i : ℕ) (hi : i + d < N), ν ⟨i, by omega⟩ - ν ⟨i + d, hi⟩ ≤ d * M := by sorry
