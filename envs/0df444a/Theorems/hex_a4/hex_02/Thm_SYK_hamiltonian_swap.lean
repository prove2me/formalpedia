-- Prove2me | Theorems.hex_a4.hex_02.Thm_SYK_hamiltonian_swap
-- name    : SYK.hamiltonian_swap
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T10:59:32.018018+00:00
-- url     : https://prove2.me/theorems/a402884b-b1a5-5776-af37-341acc12b5a1
-- title:
--   SYK: hamiltonian swap
-- statement:
--   Relabelling the two selected Majorana generators induces a signed
--   permutation of the Gaussian interaction coordinates.
--
--   Source: https://github.com/TokyoProbabilityGroup/SYK_CLT/blob/89f791ed4546496f0ad606d9b68807024f7c2924/SYK/CLT/Chaos/CliffordSignParity.lean#L347-L362
-- source:
--   https://github.com/TokyoProbabilityGroup/SYK_CLT/blob/89f791ed4546496f0ad606d9b68807024f7c2924/SYK/CLT/Chaos/CliffordSignParity.lean#L347-L362

module
public import Definitions.hex_23.hex_1b.Def_SYK_Probability_GaussianChaos_Basic
public import Definitions.hex_67.hex_b4.Def_SYK_Model_Majorana
public import Definitions.hex_3b.hex_e3.Def_SYK_Model_FiniteDimensionalGibbs
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Definitions.hex_bc.hex_74.Def_SYK_CLT_Chaos_CliffordSignParity
set_option autoImplicit true
@[expose] public section
public section
open scoped BigOperators
open MeasureTheory ProbabilityTheory
open SYK.GaussianChaos
open SYK

theorem SYK.hamiltonian_swap (P : Params) {A : Type*}
    [Ring A] [StarRing A] [Algebra ℂ A] [StarModule ℂ A]
    (M : MajoranaSystem P.N A) (i j : Fin P.N) (hij : i ≠ j) :
    ∃ c : InteractionIndex P.N P.q → ℝ,
      (∀ s, c s = 1 ∨ c s = -1) ∧
      ∃ U V : A, U * V = 1 ∧ V * U = 1 ∧
        ∀ J : InteractionIndex P.N P.q → ℝ,
          hamiltonian P M
            (fun s => c s * J (MajoranaSystem.swapInteractionIndex i j s)) =
            U * hamiltonian P M J * V := by sorry
