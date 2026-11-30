-- Prove2me | Theorems.hex_93.hex_88.Thm_TendstoLocallyUniformlyOn_fderiv_pi
-- name    : TendstoLocallyUniformlyOn.fderiv_pi
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T02:19:05.513351+00:00
-- url     : https://prove2.me/theorems/93886c5e-6afd-5096-add1-0951c18070d4
-- title:
--   Tendsto Locally Uniformly On: fderiv pi
-- statement:
--   Locally uniform convergence of holomorphic maps gives locally uniform convergence
--   of their Fréchet derivatives in operator norm.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/SeveralComplexVariables/LocallyUniform.lean#L148-L172
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/SeveralComplexVariables/LocallyUniform.lean#L148-L172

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

theorem TendstoLocallyUniformlyOn.fderiv_pi
    {U : Set (ι → ℂ)} {l : Filter κ} [l.NeBot]
    {f : κ → (ι → ℂ) → F} {g : (ι → ℂ) → F}
    (hlim : TendstoLocallyUniformlyOn f g l U)
    (hf : ∀ᶠ n in l, AnalyticOnNhd ℂ (f n) U) (hU : IsOpen U) :
    TendstoLocallyUniformlyOn (fun n => fderiv ℂ (f n)) (fderiv ℂ g) l U := by sorry
