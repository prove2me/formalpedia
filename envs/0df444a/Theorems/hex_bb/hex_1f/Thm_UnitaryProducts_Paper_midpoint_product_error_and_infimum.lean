-- Prove2me | Theorems.hex_bb.hex_1f.Thm_UnitaryProducts_Paper_midpoint_product_error_and_infimum
-- name    : UnitaryProducts.Paper.midpoint_product_error_and_infimum
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T20:31:01.944172+00:00
-- url     : https://prove2.me/theorems/bb1fe028-189d-5db7-b7cc-fb07889987af
-- title:
--   Paper: midpoint product error and infimum
-- statement:
--   **Auxiliary integrated midpoint estimate on $[0,T]$** (midpoint products for a family on
--   $[0,T]$). This is the form of
--   the auxiliary integrated midpoint estimate for a family on $[0,T]$; the normalized auxiliary form
--   is `path_midpoint_product_error_and_infimum`,
--   which is equivalent under $t=Ts$ (`midpoint_product_error_and_infimum_of_path`). Let $F$ be an
--   odd function and $H$ a regulated Hermitian family on $[0,T]$ generating $U$. (i) The
--   midpoint product $W$ of $H^{(F)}$ on checkpoints
--   $t_0,\dots,t_n$ satisfies $\|W-U(T)\|\le\sum_j\int_{t_j}^{t_{j+1}}\|H(t)-H(t_{j+1/2})\|\,dt
--   +T\max_j\|H(t_{j+1/2})-H^{(F)}(t_{j+1/2})\|$. (ii) For every $\varepsilon>0$, some checkpoints make
--   the first term less than $\varepsilon$.
--
--   Reading the statement against the paper:
--   * `osc n t` is the first term, $\sum_j\int_{t_j}^{t_{j+1}}\|H(x)-H(t_{j+1/2})\|\,dx$.
--   * "Odd function" is `∀ x, F (-x) = -F x`. $H^{(F)}$ is
--     `(levelFunctionData F).2 H`, and at a sample it is `(levelFunctionData F).1`.
--   * The checkpoints $t_0,\dots,t_n$ are `(variationCheckpoints H T n).2.1 t`: `t` nondecreasing with
--     $t_0=0$ and $t_n=T$.
--   * The maximum is `⨆ j : Fin n`. At $n=0$ this would be the junk value $0$, but $t_0=0<T=t_n$
--     forces $n\ge1$, so it is a maximum over a nonempty finite set.
--   * (ii) is `sInf {…} = 0` over all $n$ and all checkpoints. The set is nonempty and bounded below by
--     $0$, so this is the genuine infimum, and it says exactly that every $\varepsilon>0$ exceeds
--     `osc n t` for some checkpoints (`exists_lt_of_csInf_lt`).
--   * The proof of (i) uses only that $F$ is odd.
--   * Stronger than the paper's setting: no $d\ge1$.
--
--   The proof projects (i) and (ii) out of `fine_steps_split`. (ii) follows the paper: the nodes of a
--   step function uniformly close to $H$ (Dieudonné (7.6.1), `exists_pieces_of_regulated`) are
--   checkpoints with small oscillation. (i) differs in form: instead of applying the Duhamel bound once
--   to the evolution of the piecewise-constant family $G$, the proof compares $U$ with the frozen
--   exponential on each interval and telescopes (`piecewise_product_error_le_integral`), then splits
--   each integrand at the midpoint sample; the two bookkeepings agree, and the evolution of $G$ is never
--   built.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Paper/EvolutionAndFineSteps.lean#L80-L92
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Paper/EvolutionAndFineSteps.lean#L80-L92

module
public import Definitions.hex_bc.hex_e4.Def_UnitaryProducts_Approximation_MidpointError
public import Definitions.hex_b5.hex_51.Def_UnitaryProducts_Evolution_RoundedClockEvolution
public import Definitions.hex_aa.hex_24.Def_UnitaryProducts_Paper_EvolutionAndFineSteps
set_option autoImplicit true
@[expose] public section
public section
open scoped Matrix.Norms.L2Operator ENNReal
open Complex Set MeasureTheory
noncomputable section
open UnitaryProducts UnitaryProducts.Paper
variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ

theorem UnitaryProducts.Paper.midpoint_product_error_and_infimum {H U : ℝ → 𝕄} {T : ℝ} (hT : 0 < T)
    (hreg : IsRegulated H 0 T) (hH : ∀ t ∈ Icc 0 T, (H t).IsHermitian)
    (hU : IsEvolution H U 0 T) :
    let osc := fun (n : ℕ) (t : ℕ → ℝ) ↦
      ∑ j ∈ Finset.range n, ∫ x in t j..t (j+1), ‖H x-H ((t j+t (j+1))/2)‖
    (∀ F : ℝ → ℝ, (∀ x, F (-x) = -F x) →
      ∀ (n : ℕ) (t : ℕ → ℝ), (variationCheckpoints H T n).2.1 t →
      ‖midpointProduct ((levelFunctionData F).2 H) n t-U T‖ ≤
        osc n t+T*⨆ j : Fin n, ‖H ((t j+t (j+1))/2)-
          (levelFunctionData F).1 (H ((t j+t (j+1))/2))‖) ∧
    sInf {x : ℝ | ∃ (n : ℕ) (t : ℕ → ℝ), (variationCheckpoints H T n).2.1 t ∧
      x = osc n t} = 0 := by sorry
