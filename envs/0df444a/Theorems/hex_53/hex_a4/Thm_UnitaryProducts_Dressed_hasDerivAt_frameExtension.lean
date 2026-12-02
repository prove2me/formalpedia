-- Prove2me | Theorems.hex_53.hex_a4.Thm_UnitaryProducts_Dressed_hasDerivAt_frameExtension
-- name    : UnitaryProducts.Dressed.hasDerivAt_frameExtension
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T18:10:02.457155+00:00
-- url     : https://prove2.me/theorems/53a47ea5-4f3a-5ccc-9342-316cfc68f325
-- title:
--   Dressed: has Deriv At frame Extension
-- statement:
--   Supports "the periodic corrector of $D$ at $\Omega$ is the solution $Y(\tau)$,
--   $-\tfrac12\le\tau\le\tfrac12$, of" in the canonical-cell construction in Lemma A.1: the solution
--   exists.
--   `frameExtension h D Ybar` solves the corrector equation; its uniqueness is
--   `periodic_corrector_unique`.
--
--   Reading the statement against the paper:
--   * `h` is the paper's $\Omega$, and the variable is $s=\tau+\frac12$, so the paper's
--     $[-\frac12,\frac12]$ is $[0,1]$ and the right side $\tau D$ is $(s-\frac12)D$.
--   * The equation is written as $Y'=(s-\frac12)D-i(\Omega Y-Y\Omega)$, at every real $s$.
--   * `frameExtension h D Ybar 0 = Ybar` (`frameExtension_zero`), so with `Ybar`
--     $=\mathcal N(\mathrm{ad}_\Omega)(D)$ the initial condition
--     $Y(-\frac12)=\mathcal N(\mathrm{ad}_\Omega)(D)$ holds.
--   * No hypothesis on $\Omega$, $D$, or the initial value is needed.
--
--   The paper takes existence for linear initial-value problems as standard. The proof
--   differentiates the variation-of-constants formula
--   $e^{-ish}(Y_0+\int_0^s(\sigma-\frac12)e^{i\sigma h}De^{-i\sigma h}\,d\sigma)e^{ish}$: (1) the
--   derivatives of $e^{\mp ish}$ and of the integral; (2) the product rule; (3)
--   $e^{-ish}e^{ish}=1$ and $e^{ish}h=he^{ish}$ collapse the middle term to $(s-\frac12)D$.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Evolution/PiecewiseDressedComparison.lean#L136-L154
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Evolution/PiecewiseDressedComparison.lean#L136-L154

module
public import Definitions.hex_e8.hex_86.Def_UnitaryProducts_Evolution_DuhamelIntegral
public import Definitions.hex_80.hex_9e.Def_UnitaryProducts_Corrector_FrameOperator
public import Definitions.hex_16.hex_a8.Def_UnitaryProducts_Walks_LogarithmDerivative
public import Definitions.hex_5e.hex_20.Def_UnitaryProducts_Evolution_PiecewiseDressedComparison
set_option autoImplicit true
@[expose] public section
public section
open UnitaryProducts UnitaryProducts.Dressed
open scoped Matrix.Norms.L2Operator
open Complex Set MeasureTheory UnitaryProducts UnitaryProducts.Corrector Real
noncomputable section
variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ

theorem UnitaryProducts.Dressed.hasDerivAt_frameExtension (h D Ybar : 𝕄) (t : ℝ) :
    HasDerivAt (frameExtension h D Ybar)
      ((t-1/2) • D - I • (h * frameExtension h D Ybar t - frameExtension h D Ybar t * h)) t := by sorry
