-- Prove2me | Theorems.hex_5b.hex_33.Thm_GlobalTheory_T_jacobi_trudi_alternant_expansion
-- name    : GlobalTheory.T.jacobi_trudi_alternant_expansion
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T22:51:18.961025+00:00
-- url     : https://prove2.me/theorems/5b332105-421c-5062-a580-075ad96239a5
-- title:
--   T: jacobi trudi alternant expansion
-- statement:
--   The T construction uses the jacobi trudi alternant expansion property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/JacobiTrudiAlternantExpansionStatement.lean#L5-L10
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/JacobiTrudiAlternantExpansionStatement.lean#L5-L10

import Mathlib
import Definitions.hex_ee.hex_fa.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_JacobiTrudiAlternantExpansion
import Definitions.hex_07.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SchurEqJtDet
import Definitions.hex_ec.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_JacobiTrudiAlternantExpansionStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

set_option maxHeartbeats 1000000

theorem GlobalTheory.T.jacobi_trudi_alternant_expansion : ∀ {A : Type} [CommRing A] (m d : ℕ) (h : ℕ → A),
    GlobalTheory.JSW.alternant A m (GlobalTheory.JSW.staircase m) *
                 ∑ k ∈ Finset.Nat.antidiagonalTuple m d, ∏ j, MvPolynomial.C (h (k j)) * MvPolynomial.X j ^ (k j) =
      ∑ l ∈ GlobalTheory.JSW.antiParts m d,
        MvPolynomial.C (GlobalTheory.JSW.jtDet m h l) * GlobalTheory.JSW.alternant A m (fun i => l i + GlobalTheory.JSW.staircase m i) := by sorry
