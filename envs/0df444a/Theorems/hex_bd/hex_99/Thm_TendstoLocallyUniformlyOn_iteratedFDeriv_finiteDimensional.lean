-- Prove2me | Theorems.hex_bd.hex_99.Thm_TendstoLocallyUniformlyOn_iteratedFDeriv_finiteDimensional
-- name    : TendstoLocallyUniformlyOn.iteratedFDeriv_finiteDimensional
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T02:20:11.489412+00:00
-- url     : https://prove2.me/theorems/bd99e41e-bae8-53be-9417-0e5e2fff37cb
-- title:
--   Tendsto Locally Uniformly On: iterated FDeriv finite Dimensional
-- statement:
--   All iterated Fréchet derivatives converge locally uniformly on a finite-dimensional
--   complex domain, in multilinear operator norm.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/SeveralComplexVariables/LocallyUniform.lean#L253-L267
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/SeveralComplexVariables/LocallyUniform.lean#L253-L267

module
public import Definitions.hex_ec.hex_32.Def_SeveralComplexVariables_Basic
public import Definitions.hex_07.hex_03.Def_SeveralComplexVariables_Derivatives
public import Definitions.hex_ff.hex_27.Def_SeveralComplexVariables_CauchyEstimates
public import Mathlib.Analysis.Complex.LocallyUniformLimit
public import Mathlib.Analysis.Normed.Group.FunctionSeries
public import Mathlib.Topology.Algebra.InfiniteSum.TsumUniformlyOn
public import Definitions.hex_83.hex_8c.Def_SeveralComplexVariables_LocallyUniform
set_option autoImplicit true
@[expose] public section
public section
open Filter Set
open scoped Classical
variable {ι κ F : Type*} [Fintype ι]
  [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]

theorem TendstoLocallyUniformlyOn.iteratedFDeriv_finiteDimensional
    {U : Set E} {l : Filter κ} [l.NeBot] {f : κ → E → F} {g : E → F}
    (hlim : TendstoLocallyUniformlyOn f g l U)
    (hf : ∀ᶠ n in l, AnalyticOnNhd ℂ (f n) U) (hU : IsOpen U) (k : ℕ) :
    TendstoLocallyUniformlyOn (fun n => iteratedFDeriv ℂ k (f n))
      (iteratedFDeriv ℂ k g) l U := by sorry
