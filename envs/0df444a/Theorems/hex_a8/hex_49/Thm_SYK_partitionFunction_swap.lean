-- Prove2me | Theorems.hex_a8.hex_49.Thm_SYK_partitionFunction_swap
-- name    : SYK.partitionFunction_swap
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T11:00:41.618137+00:00
-- url     : https://prove2.me/theorems/a84944b1-f8f6-5357-ae3a-2157db4eec74
-- title:
--   SYK: partition Function swap
-- statement:
--   Vertex transposition invariance of the finite partition function, with
--   the signs required by the canonical ordering of interaction words.
--
--   Source: https://github.com/TokyoProbabilityGroup/SYK_CLT/blob/89f791ed4546496f0ad606d9b68807024f7c2924/SYK/CLT/Chaos/CliffordSignParity.lean#L411-L432
-- source:
--   https://github.com/TokyoProbabilityGroup/SYK_CLT/blob/89f791ed4546496f0ad606d9b68807024f7c2924/SYK/CLT/Chaos/CliffordSignParity.lean#L411-L432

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

theorem SYK.partitionFunction_swap {d : Type*} [Fintype d] [DecidableEq d]
    (P : Params) (M : MajoranaSystem P.N (Matrix d d ℂ))
    (i j : Fin P.N) (hij : i ≠ j) (β : ℝ) :
    ∃ c : InteractionIndex P.N P.q → ℝ,
      (∀ s, c s = 1 ∨ c s = -1) ∧
      ∀ J : InteractionIndex P.N P.q → ℝ,
        SYK.partitionFunction (β : ℂ)
          (hamiltonian P M
            (fun s => c s * J (MajoranaSystem.swapInteractionIndex i j s))) =
          SYK.partitionFunction (β : ℂ) (hamiltonian P M J) := by sorry
