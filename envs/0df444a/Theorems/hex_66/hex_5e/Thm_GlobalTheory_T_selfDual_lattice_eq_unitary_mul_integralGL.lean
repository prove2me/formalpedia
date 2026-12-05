-- Prove2me | Theorems.hex_66.hex_5e.Thm_GlobalTheory_T_selfDual_lattice_eq_unitary_mul_integralGL
-- name    : GlobalTheory.T.selfDual_lattice_eq_unitary_mul_integralGL
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T11:36:22.417537+00:00
-- url     : https://prove2.me/theorems/665e14fc-ced0-52c1-a08c-a3f8b276721c
-- title:
--   T: self Dual lattice eq unitary mul integral GL
-- statement:
--   The T construction uses the self Dual lattice eq unitary mul integral GL property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/SelfDualLatticeEqUnitaryMulIntegralGLStatement.lean#L8-L14
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/SelfDualLatticeEqUnitaryMulIntegralGLStatement.lean#L8-L14

import Mathlib
import Definitions.hex_53.hex_52.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SelfDualLatticeEqUnitaryMulIntegralGL
import Mathlib
import Definitions.hex_1e.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SelfDualOne
import Definitions.hex_83.hex_93.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LatticeModelVacuumTranslateClassesIndependent
import Definitions.hex_3c.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SelfDualLatticeEqUnitaryMulIntegralGLStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.selfDual_lattice_eq_unitary_mul_integralGL : ∀ (L : Type) [Field L] [Valued L (WithZero (Multiplicative ℤ))] [CompleteSpace L] (ϖ : L) (σ : L →+* L) (q n : ℕ) (JS : GL (Fin n) L),
    Formalism.UG.IsUnramInv ϖ σ q → Odd q → JS ∈ Formalism.UG.GLint (Fin n) (Formalism.UG.intL L) →
    (∀ i j, σ ((JS : Matrix (Fin n) (Fin n) L) i j) = (JS : Matrix (Fin n) (Fin n) L) j i) →
    ∀ a : GL (Fin n) L, GlobalTheory.Hk3.HoweG.SelfDual σ JS a →
      ∃ g : Formalism.UG.UJ σ (JS : Matrix (Fin n) (Fin n) L), ∃ k : GL (Fin n) L, k ∈ Formalism.UG.GLint (Fin n) (Formalism.UG.intL L) ∧
        a = (g : GL (Fin n) L) * k := by sorry
