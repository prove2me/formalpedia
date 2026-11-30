-- Prove2me | Theorems.hex_87.hex_b9.Thm_GlobalTheory_CuspCoef_eventually_vanish
-- name    : GlobalTheory.CuspCoef.eventually_vanish
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T22:36:27.773821+00:00
-- url     : https://prove2.me/theorems/87b92a69-0f6e-5f4c-829b-2cef5c7446c4
-- title:
--   Cusp Coef: eventually vanish
-- statement:
--   The Cusp Coef construction uses the eventually vanish property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/IsSupercuspidalOfIsCuspidal.lean#L141-L156
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/IsSupercuspidalOfIsCuspidal.lean#L141-L156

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

theorem GlobalTheory.CuspCoef.eventually_vanish {N : ℕ} {ϖ : kˣ} (hϖ : valuation k (ϖ : k) = uniformizer k)
    {V : Type} [AddCommGroup V] [Module ℂ V] (π : Representation ℂ (GL (Fin N) k) V)
    (hJ : ∀ (r t : ℕ) (h : r + t = N), 0 < r → 0 < t →
      Subsingleton (Jacquet π (unipRad k (two (stdSum h)))))
    (x : V) (m : Module.Dual ℂ V) (hm : IsOpen {g | π.dual g m = m}) (r : ℕ) (hr0 : 0 < r) (hrN : r < N) :
    ∀ᶠ M : ℕ in atTop, ∀ ν : Fin N → ℤ, Antitone ν → (M : ℤ) ≤ ν ⟨r - 1, by omega⟩ - ν ⟨r, hrN⟩ →
      m (π (GlobalTheory.GLDoubling.torusElt k (Fin N) ϖ ν) x) = 0 := by sorry
