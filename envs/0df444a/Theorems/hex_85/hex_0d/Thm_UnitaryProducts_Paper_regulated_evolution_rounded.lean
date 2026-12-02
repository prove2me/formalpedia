-- Prove2me | Theorems.hex_85.hex_0d.Thm_UnitaryProducts_Paper_regulated_evolution_rounded
-- name    : UnitaryProducts.Paper.regulated_evolution_rounded
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T20:26:28.664621+00:00
-- url     : https://prove2.me/theorems/850d6bfd-102a-5cc7-967b-b5e34e863a4d
-- title:
--   Paper: regulated evolution rounded
-- statement:
--   Supports the existence-and-uniqueness claim of §2.1 ("Every regulated family $G$ on $[0,b]$
--   generates exactly one $V$", here with $H$, $U$, $T$) and the two paragraphs after it in §2.1: for
--   piecewise-constant $G$, "$V(b)$ is (2.4) (`eq:piecewise-product`)", and
--   the rounded-clock identity (2.5) (`eq:rounded`), $V(T) = e^{-iTH(1)/(2N)} W_N e^{iTH(0)/(2N)}$.
--
--   Reading the statement against the paper:
--   * Uniqueness is `EqOn V U (Icc 0 T)`: evolutions are compared on $[0,T]$ only, where they live.
--   * The clause `HasDerivWithinAt U (-I • (H t * U t)) (Icc 0 T) t` at every point where $H$ is
--     continuous relative to $[0,T]$ is an addition to the paper's statement; it is one-sided at the
--     ends.
--   * A piecewise-constant family is given by durations `τ j > 0`; `switchTime τ j` is
--     $t_j = \tau_0 + \dots + \tau_{j-1}$, the last switch time is $T$, and $H$ is constrained only on
--     the open pieces $(t_j, t_{j+1})$. `pieceProduct τ A n` is (2.4) (`eq:piecewise-product`).
--   * In the second conjunct, `⌊N * t / T + 1/2⌋` cast to `ℝ` is the rounded clock $q(Nt/T)$,
--     `(unitProduct (fun s ↦ (T/N) • H s) N).1` is $W_N$ (Definition 2.3), and `evol A u` is
--     $e^{-iuA}$.
--   * The rounded-clock conjunct assumes only $H$ Hermitian on $[0,1]$, $T > 0$ and $N \ge 1$: the
--     rounded clock is piecewise constant, hence regulated, whatever $H$ is.
--
--   The proof follows the paper's: (1) the first conjunct is `regulated_evolution`, whose existence
--   half builds the evolution by hand (`exists_evolution_of_regulated`) instead of citing Dieudonné,
--   and whose piecewise clause glues the frozen evolutions (`exists_piecewise_evolution`); (2) the
--   rounded clock holds $H(j/N)$ on the piece around $jT/N$, with half pieces at the ends; (3) the
--   piecewise clause gives $V(T)$ as the induced product, and moving the first half step into a phase
--   gives (2.5) (`eq:rounded`).
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Evolution/RoundedClockEvolution.lean#L255-L271
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Evolution/RoundedClockEvolution.lean#L255-L271

module
public import Definitions.hex_4d.hex_8f.Def_UnitaryProducts_Comparison_UnitSteps
public import Definitions.hex_b5.hex_51.Def_UnitaryProducts_Evolution_RoundedClockEvolution
set_option autoImplicit true
@[expose] public section
public section
open scoped Matrix.Norms.L2Operator
open Complex Set Real Filter MeasureTheory
noncomputable section
open UnitaryProducts UnitaryProducts.Paper
variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ

theorem UnitaryProducts.Paper.regulated_evolution_rounded :
    (∀ (H : ℝ → 𝕄) (T : ℝ), 0 < T → (∀ t ∈ Icc 0 T, (H t).IsHermitian) →
      IsRegulated H 0 T →
      ∃ U : ℝ → 𝕄, IsEvolution H U 0 T ∧
        (∀ V : ℝ → 𝕄, IsEvolution H V 0 T → EqOn V U (Icc 0 T)) ∧
        (∀ t ∈ Icc 0 T, ContinuousWithinAt H (Icc 0 T) t →
          HasDerivWithinAt U (-I • (H t * U t)) (Icc 0 T) t) ∧
        ∀ (τ : ℕ → ℝ) (A : ℕ → 𝕄) (n : ℕ), (∀ j, 0 < τ j) → UnitaryProducts.switchTime τ n = T →
          (∀ j < n, ∀ s ∈ Ioo (UnitaryProducts.switchTime τ j) (UnitaryProducts.switchTime τ (j+1)),
            H s = A j) →
          U T = UnitaryProducts.pieceProduct τ A n) ∧
    (∀ (H : ℝ → 𝕄), (∀ s ∈ Icc (0 : ℝ) 1, (H s).IsHermitian) →
      ∀ (T : ℝ) (N : ℕ), 0 < T → 1 ≤ N →
      ∀ V : ℝ → 𝕄, IsEvolution (fun t ↦ H ((⌊(N : ℝ) * t / T + 1 / 2⌋ : ℝ) / N)) V 0 T →
        V T = UnitaryProducts.evol (H 1) (T/(2*N)) * (unitProduct (fun s ↦ (T/N) • H s) N).1 *
          UnitaryProducts.evol (H 0) (-(T/(2*N)))) := by sorry
