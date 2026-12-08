-- Prove2me | Theorems.hex_a9.hex_bc.Thm_StreamDQI_lemma_D_1
-- name    : StreamDQI.lemma_D_1
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T09:37:43.678227+00:00
-- url     : https://prove2.me/theorems/a9bc43ff-6b30-5185-b56b-24153f97ab6a
-- title:
--   Lemma D.1 (p. 44): score distribution of a uniformly random completion: pointwise upper and window lower bounds
-- statement:
--   Fix $\ell\ge1$ and a compact interval $J=[j_1,j_2]\subset(1/2,1)$. There are $\delta,C>0$ such that for all sufficiently large $n=q-1$: for every instance, every set of $j\le\delta n$ rows with consistent prescribed jets, $\pi$ the score law on the remaining $N=n-j$ rows of a uniform polynomial of $P_K$ with these jets, $\mu_N(w)=\Pr[\mathrm{Bin}(N,\rho)=w]$ and $r=n/(\ln n)^{10}$: (D.2) $\pi(w)\le C\sqrt n\exp(Cn/(\ln n)^{30})\mu_N(w)$ for $w/N\in J$; (D.3) $\pi\{w:|w-zN|\le r\}\ge e^{-Cr}\mu_N(\lfloor zN\rfloor)$ for $z\in J$. For every fixed $c_0>0$ the window bound also holds with $c_0r$ in place of $r$, with its own constant $C'$ and threshold.
--
--   Differences from the source:
--   - reading: constants δ, C and the O(r) in (D.3), for fixed J (Appendix D fixes ℓ) → δ, C, C' and the thresholds depend on ℓ and J (C' also on the multiple c₀); reason: Appendix D fixes ℓ and α ("For fixed ℓ, α", p. 43) and the proof's constants depend on ℓ and on τ chosen from J ("(ln n)^{O_{ℓ,γ}(1)}", p. 47)
--   - encoding: prescribe consistent jets at any j ≤ δn rows → a row set J₀ with |J₀| ≤ δn and jets y such that some polynomial of P_K has these jets; reason: definition of consistency
-- source:
--   arXiv:2610.01902v2, Lemma D.1, p. 44

import Mathlib
import Definitions.hex_80.hex_88.Def_StreamDQI_Hermite

set_option autoImplicit false

namespace StreamDQI

/-- **Lemma D.1** (score estimates under prescribed jet constraints; arXiv:2610.01902v2, p. 44).
Fix `ℓ ≥ 1` and a compact interval `J = [j₁, j₂] ⊂ (1/2, 1)`. There are constants `δ, C > 0` such
that for all sufficiently large `n = q − 1`: prescribe consistent jets `y_i` at any `j ≤ δ n` rows
`i ∈ J₀`, choose a polynomial uniformly among all `P ∈ P_K` satisfying these constraints, let `π`
be its score distribution on the remaining `N = n − j` rows, `µ_N(w) = Pr[Bin(N, ρ) = w]` and
`r = n/(ln n)^{10}`. Uniformly over the instance and the prescribed jets,
(D.2) `π(w) ≤ F_n µ_N(w)` for `w/N ∈ J`, `F_n = C √n exp(C n/(ln n)^{30})`;
(D.3) `π{w : |w − zN| ≤ r} ≥ e^{−O(r)} µ_N(⌊zN⌋)` for `z ∈ J`.
The second bound also holds for any fixed positive multiple `c₀ r` of `r` (with its own constant
and threshold). The constants depend on `ℓ` and `J` (Appendix D fixes `ℓ`). -/
theorem lemma_D_1 (ℓ : ℕ) (hℓ : 1 ≤ ℓ) (j₁ j₂ : ℝ) (hj₁ : 1 / 2 < j₁) (hj : j₁ ≤ j₂)
    (hj₂ : j₂ < 1) :
    ∃ δ C : ℝ, 0 < δ ∧ 0 < C ∧
      (∃ n₀ : ℕ, ∀ (q : ℕ) [Fact q.Prime], n₀ ≤ q - 1 →
        ∀ S : Fin (q - 1) → Finset (Sym q ℓ), IsInstance S →
        ∀ (J₀ : Finset (Fin (q - 1))) (y : Fin (q - 1) → Sym q ℓ),
          (J₀.card : ℝ) ≤ δ * ((q : ℝ) - 1) → (consistentPolys J₀ y).Nonempty →
          (∀ w : ℕ, (w : ℝ) / ((q - 1 - J₀.card : ℕ) : ℝ) ∈ Set.Icc j₁ j₂ →
            piDist S J₀ y w ≤ C * Real.sqrt ((q : ℝ) - 1) *
              Real.exp (C * ((q : ℝ) - 1) / Real.log ((q : ℝ) - 1) ^ 30) *
              binomPMF (q - 1 - J₀.card) (rhoL q ℓ) w) ∧
          (∀ z ∈ Set.Icc j₁ j₂,
            Real.exp (-(C * (((q : ℝ) - 1) / Real.log ((q : ℝ) - 1) ^ 10))) *
                binomPMF (q - 1 - J₀.card) (rhoL q ℓ) ⌊z * ((q - 1 - J₀.card : ℕ) : ℝ)⌋₊ ≤
              ∑ w ∈ (Finset.range (q - 1 - J₀.card + 1)).filter (fun w : ℕ =>
                  |(w : ℝ) - z * ((q - 1 - J₀.card : ℕ) : ℝ)| ≤
                    ((q : ℝ) - 1) / Real.log ((q : ℝ) - 1) ^ 10), piDist S J₀ y w)) ∧
      (∀ c₀ : ℝ, 0 < c₀ → ∃ C' : ℝ, 0 < C' ∧ ∃ n₁ : ℕ, ∀ (q : ℕ) [Fact q.Prime], n₁ ≤ q - 1 →
        ∀ S : Fin (q - 1) → Finset (Sym q ℓ), IsInstance S →
        ∀ (J₀ : Finset (Fin (q - 1))) (y : Fin (q - 1) → Sym q ℓ),
          (J₀.card : ℝ) ≤ δ * ((q : ℝ) - 1) → (consistentPolys J₀ y).Nonempty →
          ∀ z ∈ Set.Icc j₁ j₂,
            Real.exp (-(C' * (((q : ℝ) - 1) / Real.log ((q : ℝ) - 1) ^ 10))) *
                binomPMF (q - 1 - J₀.card) (rhoL q ℓ) ⌊z * ((q - 1 - J₀.card : ℕ) : ℝ)⌋₊ ≤
              ∑ w ∈ (Finset.range (q - 1 - J₀.card + 1)).filter (fun w : ℕ =>
                  |(w : ℝ) - z * ((q - 1 - J₀.card : ℕ) : ℝ)| ≤
                    c₀ * (((q : ℝ) - 1) / Real.log ((q : ℝ) - 1) ^ 10)), piDist S J₀ y w) := by sorry

end StreamDQI
