-- Prove2me | Theorems.hex_c8.hex_56.Thm_GlobalTheory_T_exists_elementaryDivisors_integral_preimage_lattice
-- name    : GlobalTheory.T.exists_elementaryDivisors_integral_preimage_lattice
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T11:30:29.200037+00:00
-- url     : https://prove2.me/theorems/c85696b2-951f-55bc-b9f0-2b52feb14ef1
-- title:
--   T: exists elementary Divisors integral preimage lattice
-- statement:
--   The T construction uses the exists elementary Divisors integral preimage lattice property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/ExistsElementaryDivisorsIntegralPreimageLatticeStatement.lean#L8-L15
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/ExistsElementaryDivisorsIntegralPreimageLatticeStatement.lean#L8-L15

import Mathlib
import Definitions.hex_e2.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsElementaryDivisorsIntegralPreimageLattice
import Definitions.hex_1e.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SelfDualOne
import Definitions.hex_83.hex_93.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LatticeModelVacuumTranslateClassesIndependent
import Definitions.hex_bb.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_DvdPowZeroIff
import Definitions.hex_24.hex_65.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsElementaryDivisorsIntegralPreimageLatticeStatement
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

theorem GlobalTheory.T.exists_elementaryDivisors_integral_preimage_lattice : ∀ (L : Type) [Field L] [Valued L (WithZero (Multiplicative ℤ))] (ϖ : L),
    Valued.v ϖ = ((Multiplicative.ofAdd (-1 : ℤ) : Multiplicative ℤ) : WithZero (Multiplicative ℤ)) →
    ∀ (n n' : ℕ) (x : Matrix (Fin n') (Fin n) L),
    ∃ V : GL (Fin n) L, V ∈ Formalism.UG.GLint (Fin n) (Formalism.UG.intL L) ∧ ∃ a : Fin n → ℕ,
      ∀ c : Fin n → L, (∀ j, c j ∈ Formalism.UG.intL L) →
        ((∀ i, (x *ᵥ ((V : Matrix (Fin n) (Fin n) L) *ᵥ c)) i ∈ Formalism.UG.intL L) ↔
          ∀ j, GlobalTheory.Hk3.IntWitt.DvdPow ϖ (a j) (c j)) := by sorry
