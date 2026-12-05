-- Prove2me | Theorems.hex_96.hex_0d.Thm_Helfgott_thm_13_2_1_repaired_gap_book
-- name    : Helfgott.thm_13_2_1_repaired_gap_book
-- status  : Open
-- author  : @Barry_Wu
-- created : 2026-12-05T10:22:05.82876+00:00
-- url     : https://prove2.me/theorems/960db234-c450-5218-9656-d27e412acbb5
-- title:
--   Repaired Theorem 13.2.1 gap representative, integral-to-Abel step (book normalisation)
-- statement:
--   ## Repaired Theorem 13.2.1: the integral-to-Abel step (book normalisation)
--
--   The central structural estimate of calr3/ternary-goldbach (`MinorArcs/Thm1321.lean:
--   thm_13_2_1_repaired`). With $u=|S_a|^2$, $v=|S_{\eta_*}|$, $a$ supported on primes
--   $>\sqrt{x}$, a non-increasing envelope $g$ and the mixed major-arc family
--   $M_n=\mathfrak M_{8,n}$ for $n\le r_0$, $\mathfrak M_{8,n}(y)$ for $n>r_0$ with $y=x/49$,
--   $$\int_{\mathfrak M_{8,r_0}^c}|S_a|^2|S_{\eta_*}|
--   \le g(r_0)\Bigl(H(r_0)-\int_{\mathfrak M_{8,r_0}}|S_a|^2\Bigr)
--   +\sum_{r_0<n\le r_1}g(n)\bigl(H(n)-H(n-1)\bigr),$$
--   where $H(n)=\mathrm{Hl2y}(x,T,r_1,n)$ and $T=\sum_n|a_n|^2$.
--
--   This is the bridge from the integral on the minor arcs to the discrete Abel sum; it is
--   obtained from the abstract `prop_13_1_2` with the corrected $\delta_0=392$ and the
--   scale erratum repair. Its left-hand side is an integral, so it is an intermediate node in
--   the peeling of `minor_total_abel_assembly_book`.
-- source:
--   calr3/ternary-goldbach MinorArcs/Thm1321.lean: thm_13_2_1_repaired.

import Definitions.hex_d8.hex_f2.Def_Helfgott_ArcCounting
import Definitions.hex_08.hex_1b.Def_Helfgott_NumericsCore
import Mathlib
open MeasureTheory Set Finset
open scoped BigOperators

/-- Hypotheses on a: prime support > √x and ℓ¹. -/
def PrimeSupportedBook (x : ℝ) (a : ℕ → ℂ) : Prop :=
  (∀ n, a n ≠ 0 → n.Prime ∧ √x < n) ∧ Summable fun n => ‖a n‖

/-- ℓ² majorant for the y-arcs: (12.42) with delta_0=392 below r_1, T at r_1. -/
noncomputable def Hl2yBook (x T : ℝ) (r₁ n : ℕ) : ℝ :=
  if n < r₁ then (Real.log (2 * ((n : ℝ) + 1)) + 2) / (Real.log (2 * √(x / 784)) + Helfgott.cE) * T
  else T

namespace Helfgott

/-- The mixed family of major arcs. -/
def MmixBook (x : ℝ) (r₀ n : ℕ) : Set (AddCircle (1:ℝ)) :=
  if n ≤ r₀ then majorArcs 8 n x else majorArcs 8 n (x / κ)

theorem thm_13_2_1_repaired_gap_book (x : ℝ) (hx : 0 < x)
    {a : ℕ → ℂ} (ha : PrimeSupportedBook x a)
    {g : ℕ → ℝ} {r₀ r₁ : ℕ} (h01 : r₀ ≤ r₁) (hr₀ : 1e5 ≤ (r₀ : ℝ))
    (hx1 : (20000 * (r₁ : ℝ)) ^ 2 ≤ x / 784)
    (hρ : 2 * (r₁ : ℝ) ≤ (2 * √(x / 784)) ^ (0.6 : ℝ))
    (hg : ∀ n, r₀ ≤ n → n < r₁ → g (n + 1) ≤ g n) (hg0 : 0 ≤ g r₁)
    (hv₀ : ∀ α ∉ majorArcs 8 r₀ x, ‖coordinatedExpSum etaStar x α‖ ≤ g r₀)
    (hv : ∀ n, r₀ < n → n ≤ r₁ → ∀ α ∉ majorArcs 8 n (x / (κ : ℝ)),
      ‖coordinatedExpSum etaStar x α‖ ≤ g n) :
    (∫ α in (majorArcs 8 r₀ x)ᶜ,
      ‖expSum (fun n => ((a n) : ℂ)) α‖ ^ 2 * ‖coordinatedExpSum etaStar x α‖
        ∂AddCircle.haarAddCircle) ≤
      g r₀ * (Hl2yBook x (∑' n, ‖a n‖ ^ 2) r₁ r₀ -
          ∫ α in majorArcs 8 r₀ x,
            ‖expSum (fun n => ((a n) : ℂ)) α‖ ^ 2 ∂AddCircle.haarAddCircle) +
        ∑ n ∈ Finset.Ioc r₀ r₁, g n * (Hl2yBook x (∑' n, ‖a n‖ ^ 2) r₁ n -
          Hl2yBook x (∑' n, ‖a n‖ ^ 2) r₁ (n - 1)) := by sorry

end Helfgott
