-- Prove2me | Theorems.hex_4d.hex_9a.Thm_UnitaryProducts_Paper_fine_steps_split
-- name    : UnitaryProducts.Paper.fine_steps_split
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T18:21:16.038819+00:00
-- url     : https://prove2.me/theorems/4d9ac295-2144-5d35-a249-1aa953739f19
-- title:
--   Paper: fine steps split
-- statement:
--   Supports the auxiliary integrated midpoint estimate (fine steps) and the variation bit bound,
--   $\|W-U(T)\|\le T\ell/n+\sqrt2\,s\,2^{-k}T$ (§3.2, the display after the auxiliary integrated
--   midpoint estimate), in their form
--   for a family on $[0,T]$. The three conjuncts are the auxiliary integrated midpoint estimate, the
--   claim after it, and the auxiliary variation bound
--   on $[0,T]$; the paper's forms for a path over time $T$ follow by $t=Ts$
--   (`path_midpoint_product_error_and_infimum`, `path_midpoint_product_error_le`).
--
--   Reading the statement against the paper:
--   * `osc n t` is the first term of the auxiliary integrated midpoint estimate,
--     $\sum_j\int_{t_j}^{t_{j+1}}\|H(t)-H(t_{j+1/2})\|\,dt$, with $t_{j+1/2}$ written
--     `(t j + t (j + 1)) / 2`.
--   * Oddness of $F$ is `∀ x, F (-x) = -F x`. `(levelFunctionData F).2 H` is the family $H^{(F)}$, and
--     `(levelFunctionData F).1` is the entrywise map on one matrix.
--   * Checkpoints $t_0,\dots,t_n$ are `(variationCheckpoints H T n).2.1 t`: `t` is monotone, with
--     `t 0 = 0` and `t n = T`.
--   * $\max_j$ is `⨆ j : Fin n`, a supremum over a finite index set.
--   * The claim after the auxiliary integrated midpoint estimate is `sInf {…} = 0`, the infimum over
--   all `n` and all checkpoints `t`.
--   * Eq. (3.1): $\sigma_k\le s$ is `∀ t ∈ Icc 0 T, RowSparse s (H t - H^{(k)}(t))`, at most $s$
--     entries changed by bit truncation in each row of each $H(t)$; $s=0$ is allowed. $\ell<\infty$
--     is `(variationCheckpoints H T 0).1 T < ⊤`, so `ℓ`, its `toReal`, is the paper's $\ell$. The
--     equal-variation checkpoints are `inverseLevelTime … T n`, and `(truncation k).2.2.2 H` is
--     $H^{(k)}$.
--   * Part (i) uses only the oddness of `F`. The regulated
--     hypothesis is redundant for the auxiliary variation bound, where it follows from $\ell<\infty$.
--   * Stronger than the paper's setting: no $d\ge1$.
--   * The form of the auxiliary variation bound for $s$-sparse $H$ is `fine_steps_split_of_sparse`,
--   derived from
--     this one.
--
--   The proof follows the paper's: (i) the error of the piecewise-constant family $G$ against $U$ (eq.
--   (2.5)) is split at
--   the midpoint sample; (ii) the switch times of a step family within $\eta$ of $H$ are checkpoints
--   with oscillation term at most $2\eta T$; (3.1) the variation bound of Remark 3.9 bounds the
--   oscillation term by
--   $T\ell/n$ and Example 3.2(ii) bounds the truncation term. In (i), the paper applies eq. (2.4) once
--   to the evolution of $G$; the Lean applies it on each interval and telescopes
--   (`piecewise_product_error_le_integral`), which is equivalent and avoids building the piecewise
--   evolution.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Approximation/MidpointError.lean#L126-L234
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Approximation/MidpointError.lean#L126-L234

module
public import Definitions.hex_d4.hex_e6.Def_UnitaryProducts_Spectral_BandTransfer
public import Definitions.hex_bc.hex_e4.Def_UnitaryProducts_Approximation_MidpointError
set_option autoImplicit true
@[expose] public section
public section
open scoped Matrix.Norms.L2Operator Topology ENNReal
open Complex Set MeasureTheory Filter
noncomputable section
open UnitaryProducts UnitaryProducts.Paper
variable {d : ℕ} [NeZero d]
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ
omit [NeZero d]

theorem UnitaryProducts.Paper.fine_steps_split {H U : ℝ → 𝕄} {T : ℝ} (hT : 0 < T)
    (hreg : IsRegulated H 0 T) (hH : ∀ t ∈ Icc 0 T, (H t).IsHermitian)
    (hU : IsEvolution H U 0 T) :
    let osc := fun (n : ℕ) (t : ℕ → ℝ) ↦
      ∑ j ∈ Finset.range n, ∫ x in t j..t (j+1), ‖H x-H ((t j + t (j + 1)) / 2)‖
    let ℓ := ((variationCheckpoints H T 0).1 T).toReal
    (∀ F : ℝ → ℝ, (∀ x, F (-x) = -F x) →
      ∀ (n : ℕ) (t : ℕ → ℝ), (variationCheckpoints H T n).2.1 t →
      ‖midpointProduct ((levelFunctionData F).2 H) n t-U T‖ ≤
        osc n t+T*⨆ j : Fin n, ‖H ((t j + t (j + 1)) / 2)-
          (levelFunctionData F).1 (H ((t j + t (j + 1)) / 2))‖) ∧
    sInf {x : ℝ | ∃ (n : ℕ) (t : ℕ → ℝ), (variationCheckpoints H T n).2.1 t ∧
      x = osc n t} = 0 ∧
    (∀ s k : ℕ, (∀ t ∈ Icc 0 T, UnitaryProducts.RowSparse s (H t - (truncation k).2.2.1 (H t))) →
      (variationCheckpoints H T 0).1 T < ⊤ → ∀ n : ℕ, 1 ≤ n →
      ‖midpointProduct ((truncation k).2.2.2 H) n
          (UnitaryProducts.inverseLevelTime (fun x ↦ ((variationCheckpoints H T 0).1 x).toReal)
            T n)-U T‖ ≤
        T*ℓ/n+Real.sqrt 2 * s * ((2 : ℝ) ^ k)⁻¹*T) := by sorry
