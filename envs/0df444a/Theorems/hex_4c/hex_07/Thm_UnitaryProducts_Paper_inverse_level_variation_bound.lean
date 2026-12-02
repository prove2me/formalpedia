-- Prove2me | Theorems.hex_4c.hex_07.Thm_UnitaryProducts_Paper_inverse_level_variation_bound
-- name    : UnitaryProducts.Paper.inverse_level_variation_bound
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T18:19:31.737424+00:00
-- url     : https://prove2.me/theorems/4c07ea2b-573f-50c2-b0d7-c97cb29ae3d4
-- title:
--   Paper: inverse level variation bound
-- statement:
--   **Remark 3.9** (equal-variation checkpoints). Suppose $\ell<\infty$ and $n\ge1$. (i) The
--   equal-variation checkpoints are nondecreasing; (ii) for $t_j<x\le y<t_{j+1}$,
--   $\|H(y)-H(x)\|\le\ell/n$.
--
--   Reading the statement against the paper:
--   * `ℓ t` is the real total variation up to $t$, the `toReal` of `(variationCheckpoints H T 0).1 t`;
--     under `hfin` it is finite, so `toReal` is faithful. The paper's $\ell$ is `ℓ T`.
--   * `t := inverseLevelTime ℓ T n` are the equal-variation checkpoints: $t_0=0$, $t_j=T$ for
--     $j\ge n$, and an infimum for $0<j<n$. The second conjunct restates the paper's formula
--     $t_j=\inf\{x\in[0,T]:\ell(x)\ge j\ell/n\}$; the set contains $T$ and is bounded below, so `sInf`
--     is the infimum.
--   * (i) is `(variationCheckpoints H T n).2.1 t`: `t` is monotone with $t_0=0$ and $t_n=T$.
--   * Stronger than the paper: no $d\ge1$. Every explicit hypothesis is used.
--
--   The proof follows the paper's: (1) the superlevel sets contain $T$ and shrink as $j$ grows, so
--   their infima are nondecreasing (`inverseLevelTime_variation_mono`); (2) for $j>0$, $x>t_j$ puts a
--   point of the $j$th set below $x$, so $j\ell/n\le\ell(x)$, and for $j+1<n$, $y<t_{j+1}$ gives
--   $\ell(y)<(j+1)\ell/n$, with $0\le\ell(t)\le\ell$ at $j=0$ and $j+1=n$; (3)
--   $\|H(y)-H(x)\|\le\ell(y)-\ell(x)\le\ell/n$ (`inverseLevelTime_variation_norm_sub_le`).
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Paper/FineStepBounds.lean#L299-L320
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Paper/FineStepBounds.lean#L299-L320

module
public import Definitions.hex_60.hex_9e.Def_UnitaryProducts_Paper_Preliminaries
public import Definitions.hex_fc.hex_d3.Def_UnitaryProducts_Paper_FineStepBounds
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

theorem UnitaryProducts.Paper.inverse_level_variation_bound {H : ℝ → 𝕄} {T : ℝ} (hT : 0 < T)
    (hfin : (variationCheckpoints H T 0).1 T < ⊤) (n : ℕ) (hn : 1 ≤ n) :
    let ℓ := fun t ↦ ((variationCheckpoints H T 0).1 t).toReal
    let t := UnitaryProducts.inverseLevelTime ℓ T n
    (variationCheckpoints H T n).2.1 t ∧
    (∀ j, 0 < j → j < n →
      t j = sInf {x ∈ Icc 0 T | (j : ℝ)*ℓ T/n ≤ ℓ x}) ∧
    ∀ j < n, ∀ x y, t j < x → x ≤ y → y < t (j+1) →
      ‖H y-H x‖ ≤ ℓ T/n := by sorry
