-- Prove2me | Theorems.hex_4e.hex_ca.Thm_UnitaryProducts_Paper_corrector_entry_solutions
-- name    : UnitaryProducts.Paper.corrector_entry_solutions
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T18:12:32.275679+00:00
-- url     : https://prove2.me/theorems/4ecaf505-14ff-5b60-85a2-74de548936d6
-- title:
--   Paper: corrector entry solutions
-- statement:
--   Supports the entrywise computation in the proof of Lemma A.1: for $x\ne0$ the
--   solutions of $Y_{pq}'+ixY_{pq}=\tau D_{pq}$ are
--   $Y_{pq}(\tau)=(1/x^2-i\tau/x)D_{pq}+ce^{-i\tau x}$; then
--   $Y_{pq}(\frac12)-Y_{pq}(-\frac12)=-i(D_{pq}/x+2c\sin(x/2))$; and if $\sin(x/2)\ne0$, the
--   choice $c=-D_{pq}/(2x\sin(x/2))$ gives both end values $\mathcal N(x)D_{pq}$.
--
--   Reading the statement against the paper:
--   * `a` is $D_{pq}$ and `Y c` is the solution with constant $c$.
--   * The first two clauses say that the `Y c` are solutions and that every solution is one of them.
--   * `frameMult x` is $\mathcal N(x)=(1-(x/2)\cot(x/2))/x^2$ (eq:N-def) for $x\ne0$.
--   * At $x\in2\pi\mathbb Z\setminus\{0\}$, where $\sin(x/2)=0$, the third clause shows that the end
--     values of every solution differ by $-iD_{pq}/x$, so they agree only if $D_{pq}=0$.
--
--   The proof follows the paper's: differentiate the formula; for uniqueness,
--   $e^{i\tau x}(y-Y_0)$ has derivative $0$; for the end values,
--   $e^{\mp ix/2}=\cos(x/2)\mp i\sin(x/2)$.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Corrector/ScalarEntrySolutions.lean#L64-L122
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Corrector/ScalarEntrySolutions.lean#L64-L122

module
public import Definitions.hex_24.hex_9d.Def_UnitaryProducts_Corrector_SeparatedFrameKernel
public import Definitions.hex_e0.hex_4f.Def_UnitaryProducts_Corrector_ScalarEntrySolutions
set_option autoImplicit true
@[expose] public section
public section
open Complex Real Filter Set MeasureTheory
open scoped Topology
noncomputable section
open UnitaryProducts UnitaryProducts.Paper

theorem UnitaryProducts.Paper.corrector_entry_solutions {x : ℝ} (hx : x ≠ 0) (a : ℂ) :
    let Y : ℂ → ℝ → ℂ := fun c τ ↦
      (1 / (x : ℂ) ^ 2 - I * (τ : ℂ) / x) * a + c * Complex.exp (-(I * (τ : ℂ) * x))
    (∀ (c : ℂ) (τ : ℝ), HasDerivAt (Y c) ((τ : ℂ) * a - I * x * Y c τ) τ) ∧
    (∀ y : ℝ → ℂ, (∀ τ : ℝ, HasDerivAt y ((τ : ℂ) * a - I * x * y τ) τ) → ∃ c, y = Y c) ∧
    (∀ c : ℂ, Y c (1 / 2) - Y c (-1 / 2) = -I * (a / x + 2 * c * Real.sin (x / 2))) ∧
    (Real.sin (x / 2) ≠ 0 →
      Y (-a / (2 * x * Real.sin (x / 2))) (1 / 2) =
          UnitaryProducts.Corrector.frameMult x * a ∧
        Y (-a / (2 * x * Real.sin (x / 2))) (-1 / 2) =
          UnitaryProducts.Corrector.frameMult x * a) := by sorry
