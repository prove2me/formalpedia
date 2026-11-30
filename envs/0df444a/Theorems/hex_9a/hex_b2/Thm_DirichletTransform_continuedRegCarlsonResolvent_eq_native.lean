-- Prove2me | Theorems.hex_9a.hex_b2.Thm_DirichletTransform_continuedRegCarlsonResolvent_eq_native
-- name    : DirichletTransform.continuedRegCarlsonResolvent_eq_native
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T06:40:57.885116+00:00
-- url     : https://prove2.me/theorems/9ab2fad9-0a4d-5d32-8469-354a0c892ecc
-- title:
--   Dirichlet Transform: continued Reg Carlson Resolvent eq native
-- statement:
--   The continued kernel agrees with the native resolvent on the convergence region.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Dirichlet/Average/ResolventContinuation.lean#L118-L121
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Dirichlet/Average/ResolventContinuation.lean#L118-L121

module
public import Definitions.hex_2c.hex_e4.Def_Dirichlet_Average_Cauchy
public import Definitions.hex_a0.hex_59.Def_Dirichlet_Average_JointContinuation
public import Definitions.hex_e9.hex_0f.Def_Dirichlet_Average_ResolventContinuation
set_option autoImplicit true
@[expose] public section
open Complex MeasureTheory ProbabilityTheory Set Filter Metric
open scoped Classical Topology
public section
noncomputable section
open DirichletTransform
variable {ι : Type*} [Fintype ι]

theorem DirichletTransform.continuedRegCarlsonResolvent_eq_native (n : ℕ) {b z : ι → ℂ} {s : ℂ}
    (hb : b ∈ mvBetaConvergent) (hs : (s, z) ∈ carlsonResolventDomain) :
    continuedRegCarlsonResolvent n b z s = regCarlsonResolvent n b z s := by sorry
