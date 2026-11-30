-- Prove2me | Theorems.hex_b6.hex_c7.Thm_TendstoLocallyUniformlyOn_fderiv_finiteDimensional
-- name    : TendstoLocallyUniformlyOn.fderiv_finiteDimensional
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T02:19:19.76352+00:00
-- url     : https://prove2.me/theorems/b6c79d18-4401-51fd-8186-732d32fdd354
-- title:
--   Tendsto Locally Uniformly On: fderiv finite Dimensional
-- statement:
--   Locally uniform convergence of the Fréchet derivatives, without a choice of coordinates
--   in the statement. The target carries the operator norm.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/SeveralComplexVariables/LocallyUniform.lean#L226-L249
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/SeveralComplexVariables/LocallyUniform.lean#L226-L249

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

theorem TendstoLocallyUniformlyOn.fderiv_finiteDimensional
    {U : Set E} {l : Filter κ} [l.NeBot] {f : κ → E → F} {g : E → F}
    (hlim : TendstoLocallyUniformlyOn f g l U)
    (hf : ∀ᶠ n in l, AnalyticOnNhd ℂ (f n) U) (hU : IsOpen U) :
    TendstoLocallyUniformlyOn (fun n => fderiv ℂ (f n)) (fderiv ℂ g) l U := by sorry
