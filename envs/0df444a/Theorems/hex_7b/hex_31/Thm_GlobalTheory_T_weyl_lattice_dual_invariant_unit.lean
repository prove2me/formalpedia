-- Prove2me | Theorems.hex_7b.hex_31.Thm_GlobalTheory_T_weyl_lattice_dual_invariant_unit
-- name    : GlobalTheory.T.weyl_lattice_dual_invariant_unit
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T08:08:21.694124+00:00
-- url     : https://prove2.me/theorems/7b312a95-782b-5d87-b828-99c56b85e3bb
-- title:
--   T: weyl lattice dual invariant unit
-- statement:
--   The T construction uses the weyl lattice dual invariant unit property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/WeylLatticeDualInvariantUnitStatement.lean#L8-L12
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/WeylLatticeDualInvariantUnitStatement.lean#L8-L12

import Mathlib
import Definitions.hex_68.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_WeylLatticeDualInvariantUnit
import Mathlib
import Definitions.hex_72.hex_70.Def_Formalism_UnipotentAdelicQuotients_WeylLatDual
import Definitions.hex_6e.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PolFunApply
import Definitions.hex_bc.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_WeylLatticeDualInvariantUnitStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.IntegralityCompare
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.weyl_lattice_dual_invariant_unit : ∀ (p : ℕ) [Fact p.Prime] (T : Type) [Fintype T] (N : ℕ) (ν : T → Fin N → ℕ)
    (g : T → Matrix (Fin N) (Fin N) ℂ_[p]) (c : ℂ_[p]) (F : (T → Matrix (Fin N) (Fin N) ℂ_[p]) → ℂ_[p]),
    ‖c‖ = 1 → (∀ τ a b, ‖g τ a b‖ ≤ 1) → (∀ τ, ‖(g τ).det‖ = 1) →
    ((fun y => c * F (fun τ => g τ * y τ)) ∈ WeylLatticeDuality.DelW p T N ν ↔ F ∈ WeylLatticeDuality.DelW p T N ν) := by sorry
