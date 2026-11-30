-- Prove2me | Theorems.hex_6c.hex_e3.Thm_SYK_partitionFunction_sign_gauge
-- name    : SYK.partitionFunction_sign_gauge
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T11:00:41.588647+00:00
-- url     : https://prove2.me/theorems/6ce37952-703b-5bf2-952c-72ae65c4cd92
-- title:
--   SYK: partition Function sign gauge
-- statement:
--   **Sign-gauge invariance** of the partition function:
--   `Z_N(β; G) = Z_N(β; (χ_s(I) g_I)_I)` for every `s ∈ {±1}^N`, when `N` is even.
--
--   Source: https://github.com/TokyoProbabilityGroup/SYK_CLT/blob/89f791ed4546496f0ad606d9b68807024f7c2924/SYK/CLT/Chaos/CliffordSignParity.lean#L394-L407
-- source:
--   https://github.com/TokyoProbabilityGroup/SYK_CLT/blob/89f791ed4546496f0ad606d9b68807024f7c2924/SYK/CLT/Chaos/CliffordSignParity.lean#L394-L407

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

theorem SYK.partitionFunction_sign_gauge {n : Type*} [Fintype n] [DecidableEq n]
    (P : Params) (hN : Even P.N) (M : MajoranaSystem P.N (Matrix n n ℂ)) (β : ℝ)
    (J : InteractionIndex P.N P.q → ℝ) (s : Fin P.N → ℝ) (hs : ∀ x, s x = 1 ∨ s x = -1) :
    SYK.partitionFunction (β : ℂ) (hamiltonian P M J) =
      SYK.partitionFunction (β : ℂ)
        (hamiltonian P M (fun I => signCharacter s I * J I)) := by sorry
