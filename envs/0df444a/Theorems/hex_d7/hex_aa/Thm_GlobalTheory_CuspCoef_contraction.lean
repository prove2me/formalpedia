-- Prove2me | Theorems.hex_d7.hex_aa.Thm_GlobalTheory_CuspCoef_contraction
-- name    : GlobalTheory.CuspCoef.contraction
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T22:36:30.881842+00:00
-- url     : https://prove2.me/theorems/d7aab842-bd5c-599f-9d1d-54874c66ba99
-- title:
--   Cusp Coef: contraction
-- statement:
--   The Cusp Coef construction uses the contraction property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/IsSupercuspidalOfIsCuspidal.lean#L37-L98
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/IsSupercuspidalOfIsCuspidal.lean#L37-L98

import Mathlib
import Definitions.hex_c6.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_CartanAntitone
import Definitions.hex_11.hex_78.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SubsingletonJacquetOfPerm
import Definitions.hex_ee.hex_01.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_CentralExponentBoundOver
import Definitions.hex_d7.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_UnitaryAdmissibleMatrixCoefficient
import Definitions.hex_a4.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsSupercuspidalOfIsCuspidal
import Theorems.hex_85.hex_8c.Thm_GlobalTheory_SmGL_JacquetFiniteLength_two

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

theorem GlobalTheory.CuspCoef.contraction {N r t : ℕ} (h : r + t = N) {ϖ : kˣ} (hϖ : valuation k (ϖ : k) = uniformizer k)
    (u : GL (Fin N) k) (hu : u ∈ unipRad k (two (stdSum h))) (U : Set (GL (Fin N) k))
    (hU : U ∈ 𝓝 (1 : GL (Fin N) k)) :
    ∃ M : ℕ, ∀ ν : Fin N → ℤ, (∀ i j : Fin N, (i : ℕ) < r → r ≤ (j : ℕ) → (M : ℤ) ≤ ν i - ν j) →
      GlobalTheory.GLDoubling.torusElt k (Fin N) ϖ ν * u * (GlobalTheory.GLDoubling.torusElt k (Fin N) ϖ ν)⁻¹ ∈ U := by sorry
