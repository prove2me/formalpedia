-- Prove2me | Theorems.hex_82.hex_76.Thm_DirichletTransform_isRegCarlsonContinuation_continuedRegCarlsonResolvent
-- name    : DirichletTransform.isRegCarlsonContinuation_continuedRegCarlsonResolvent
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T06:44:34.056969+00:00
-- url     : https://prove2.me/theorems/82761d84-23ed-53cb-b690-9cebe5d4ab5d
-- title:
--   Dirichlet Transform: is Reg Carlson Continuation continued Reg Carlson Resolvent
-- statement:
--   At a fixed exterior point the resolvent is the unique entire continuation of
--   the corresponding native Carlson average.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Dirichlet/Average/ResolventContinuation.lean#L125-L132
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Dirichlet/Average/ResolventContinuation.lean#L125-L132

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

theorem DirichletTransform.isRegCarlsonContinuation_continuedRegCarlsonResolvent (n : ℕ)
    {z : ι → ℂ} {s : ℂ} (hs : (s, z) ∈ carlsonResolventDomain) :
    IsRegCarlsonContinuation (fun w => (s - w) ^ (-(n + 1 : ℤ))) z
      (fun b => continuedRegCarlsonResolvent n b z s) := by sorry
