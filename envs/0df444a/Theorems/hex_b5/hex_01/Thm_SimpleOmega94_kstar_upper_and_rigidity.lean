-- Prove2me | Theorems.hex_b5.hex_01.Thm_SimpleOmega94_kstar_upper_and_rigidity
-- name    : SimpleOmega94.kstar_upper_and_rigidity
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-14T12:13:49.721783+00:00
-- url     : https://prove2.me/theorems/b501e519-357a-5a70-b28e-1585827f64f6
-- title:
--   General k-star scale bound and near-contact rigidity (Lemma 2.1 & Theorem 2.1)
-- statement:
--   Establish the general-$k$ shared-leg sum bound (Lemma 2.1) and the $k$-star lower bound, polynomial multiplication profile calculus, and quantitative near-contact rigidity (Theorem 2.1):
--
--   1. **General-$d$ sums with shared legs (Lemma 2.1):** Over any field $K$ and $d \ge 3$ sites with price $P$ and distinct sites $y, z$ satisfying $d_P(y, z) > 0$, if nonzero tensors $T_1, \dots, T_m$ are separated by local projectors at both $y$ and $z$, then
--   \[
--     \sum_{b=1}^m e^{P(T_b) / d_P(y, z)} \;\le\; e^{P(\sum_{b=1}^m T_b) / d_P(y, z)}.
--   \]
--   2. **$k$-star scale lower bound (Theorem 2.1):** Over every field $K$, for any $k \ge 3$ and scale-$D$ price $H$ on $\{1, \dots, k\}$ with pairwise distances $d(i, j) = a_i + a_j$ ($a_i > 0$), define $H_k := (\sum_{i=1}^k a_i^{-1})^{-1}$, $D_k^*(a) := \sum_{i=1}^k a_i - (k - 2)^2 H_k$, and $u_i := 1 - (k - 2) H_k / a_i$. Whenever $u_i > 0$ for all $i$, we have $D \ge D_k^*(a)$. In particular, at $k = 4$ with arms $(1, 1, b, b)$ ($b > 0$), $D \ge 2 + \frac{2 b^2}{1 + b}$, and on the unit $4$-star $(1, 1, 1, 1)$, $D \ge 3$.
--   3. **Profiles, concavity, asymptotic slopes/intercepts, and near-contact rigidity:** Over any infinite field $K$ and $k \ge 3$ with strictly positive pairwise distances, the polynomial multiplication profiles $P_\ell(t) := \lim_{N \to \infty}(H(M_\ell(\lfloor N t \rfloor)) - D \ln N)$ are finite, continuous, nondecreasing, log-homogeneous of degree $D$, and obey concavity of $s \mapsto \exp(P_\ell(t[i \mapsto s]) / d(i, \ell))$. Their asymptotic slopes $c_{i\ell}(t) := \lim_{m \to \infty}(P_\ell(t[i \mapsto m]) - d(i, \ell)\ln m)$ are symmetric in $(i, \ell)$, continuous, nondecreasing, log-homogeneous of degree $D - d(i, \ell)$, equivariant under price symmetries, and come with nonnegative intercepts $\beta_{i\ell} + \beta_{\ell i} \le 1$ satisfying
--   \[
--     P_\ell(t) \;\le\; c_{i\ell}(t) + d(i, \ell)\ln\Bigl(t_i + \beta_{i\ell}(t)\sum_{j \neq i, \ell} t_j\Bigr).
--   \]
--   Moreover, for each $\eta \in (0, 1)$ there exists $K_\eta > 0$ (depending only on $k$ and $\eta$) such that whenever $d(i, j) = a_i + a_j$ and $\min_i u_i \ge \eta$, some $C \in \mathbb{R}$ obeys $|c_{i\ell}(u) - C| \le K_\eta (D - D_k^*(a))$ for all $i \neq \ell$.
--   4. **Explicit $k = 3$ near-degenerate bound:** For $k = 3$, $R \ge 4$, $(0 \leftrightarrow 1)$-symmetric arms $a = (1, 1, 1/R)$, and $\Delta_3 = D - D_3^*(a) \le 2 / R^3$, we have $|c_{12}(u) - c_{01}(u)| \le 5 R \Delta_3$.

import Definitions.hex_68.hex_eb.Def_SimpleOmega94_SpectralSpace
import Mathlib.Analysis.Convex.Function
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.GroupTheory.Perm.Basic
import Mathlib.Topology.Basic

set_option autoImplicit false

open Filter Topology BigOperators PiTensorProduct

namespace SimpleOmega94

/-- **Section 2: General-`k` shared-leg sum bound (Lemma 2.1), `$k$-star` scale lower bound,
polynomial multiplication profiles, and near-contact rigidity (Theorem 2.1).**

* **(0) Shared-leg sum bound (Lemma 2.1):** Over any field `K` and `d ≥ 3` sites, if `P` is a price
  with `P.dist y z > 0` and nonzero tensors `T_b` (`b : Fin m`) on `finSpace K n` are supported on
  independent subspaces at `y` and `z` (witnessed by separating projections `py, pz`), then
  `∑ b, exp (P.eval (T_b) / P.dist y z) ≤ exp (P.eval (∑ b, T_b) / P.dist y z)`.
* **(1) `$k$-star` scale lower bound (Theorem 2.1 main):** Over every field `K`, for `k ≥ 3` and
  arms `a : Fin k → ℝ` (`a i > 0`, `dist i j = a i + a j`, `u i > 0`), `DkStar ≤ H.scale`;
  in particular at `k = 4`, `2 + 2 b^2 / (1 + b) ≤ H.scale` on `(1, 1, b, b)` and `3 ≤ H.scale`
  on `(1, 1, 1, 1)`.
* **(2) Infinite-field profiles, asymptotic slopes `c_{iℓ}`, intercepts `β_{iℓ}`, upper envelopes
  `U_{iℓ}`, concavity, permutation equivariance, and near-contact rigidity (Theorem 2.1(1)–(2)).**
* **(3) Explicit `k = 3`, `(0 ↔ 1)`-symmetric `a = (1, 1, 1/R)` bound (`R ≥ 4`, `Δ_3 ≤ 2 / R^3`):**
  `|c_{12}(u) - c_{01}(u)| ≤ 5 R Δ_3`. -/
theorem kstar_upper_and_rigidity :
    -- (0) General-`d` shared-leg sum bound (Lemma 2.1) over any field `K`
    (∀ (K : Type) [Field K] {d : ℕ} (hd : 2 < d) (P : Price K d (by omega))
        (y z : Fin d) (_ : y ≠ z) (_ : 0 < P.dist y z)
        (n : Fin d → ℕ) {m : ℕ} (T : Fin m → PiTensorProduct K (finSpace K n))
        (_ : ∀ b : Fin m, T b ≠ 0)
        (py : Fin m → finSpace K n y →ₗ[K] finSpace K n y)
        (pz : Fin m → finSpace K n z →ₗ[K] finSpace K n z),
      (∀ b b' : Fin m,
        PiTensorProduct.map
          (Function.update (fun s : Fin d => (LinearMap.id : finSpace K n s →ₗ[K] finSpace K n s))
            y (py b')) (T b) = if b' = b then T b else 0) →
      (∀ b b' : Fin m,
        PiTensorProduct.map
          (Function.update (fun s : Fin d => (LinearMap.id : finSpace K n s →ₗ[K] finSpace K n s))
            z (pz b')) (T b) = if b' = b then T b else 0) →
      ∑ b : Fin m, Real.exp (P.eval (mkFinObj K n (T b)) / P.dist y z) ≤
        Real.exp (P.eval (mkFinObj K n (∑ b : Fin m, T b)) / P.dist y z)) ∧
    -- (1) `k`-star scale lower bound (Theorem 2.1 main) over every field `K`
    ((∀ (K : Type) [Field K] {k : ℕ} (hk : 2 < k) (H : ScalePrice K k (by omega))
        (a : Fin k → ℝ),
      (∀ i : Fin k, 0 < a i) →
      (∀ i j : Fin k, i ≠ j → Price.dist (some H) i j = a i + a j) →
      let Hk : ℝ := (∑ i : Fin k, (a i)⁻¹)⁻¹
      let DkStar : ℝ := (∑ i : Fin k, a i) - ((k : ℝ) - 2) ^ 2 * Hk
      let u : Fin k → ℝ := fun i => 1 - ((k : ℝ) - 2) * Hk / a i
      (∀ i : Fin k, 0 < u i) →
      DkStar ≤ H.scale) ∧
     (∀ (K : Type) [Field K] (H : ScalePrice K 4 (by omega)) (b : ℝ),
      0 < b →
      let a : Fin 4 → ℝ := ![1, 1, b, b]
      (∀ i j : Fin 4, i ≠ j → Price.dist (some H) i j = a i + a j) →
      2 + 2 * b ^ 2 / (1 + b) ≤ H.scale) ∧
     (∀ (K : Type) [Field K] (H : ScalePrice K 4 (by omega)),
      (∀ i j : Fin 4, i ≠ j → Price.dist (some H) i j = 2) →
      (3 : ℝ) ≤ H.scale)) ∧
    -- (2) Infinite-field profile, asymptotic `c_{iℓ}`, intercepts `β_{iℓ}`, upper bound `U_{iℓ}`,
    -- concavity, permutation equivariance, and near-contact rigidity (Theorem 2.1(1)–(2))
    (∀ (k : ℕ) (hk : 2 < k),
      ∃ K_rig : ℝ → ℝ, (∀ η : ℝ, 0 < η → η < 1 → 0 < K_rig η) ∧
        ∀ (K : Type) [Field K] [Infinite K]
          (H : ScalePrice K k (by omega)),
          (∀ i j : Fin k, i ≠ j → 0 < Price.dist (some H) i j) →
          ∃ (P_prof : Fin k → (Fin k → ℝ) → ℝ)
            (c_asymp : Fin k → Fin k → (Fin k → ℝ) → ℝ)
            (β : Fin k → Fin k → (Fin k → ℝ) → ℝ),
            -- (2a) Profile `P_prof` limit, site-independence, monotonicity, continuity,
            -- log-homogeneity, finite upper bound, and diagonal upper bound
            (∀ (ℓ : Fin k) (t : Fin k → ℝ), (∀ j, 0 < t j) →
              Tendsto (fun N : ℕ =>
                Price.eval (some H)
                  (polyMulKObj K ℓ (fun j => max 1 ⌊(N : ℝ) * t j⌋₊)) -
                H.scale * Real.log (N : ℝ)) atTop (𝓝 (P_prof ℓ t))) ∧
            (∀ (ℓ : Fin k) (t t' : Fin k → ℝ), (∀ j, 0 < t j) → (∀ j, 0 < t' j) →
              (∀ j, j ≠ ℓ → t j = t' j) → P_prof ℓ t = P_prof ℓ t') ∧
            (∀ (ℓ : Fin k) (t t' : Fin k → ℝ), (∀ j, 0 < t j) → (∀ j, t j ≤ t' j) →
              P_prof ℓ t ≤ P_prof ℓ t') ∧
            (∀ ℓ : Fin k, ContinuousOn (P_prof ℓ) { t : Fin k → ℝ | ∀ j, 0 < t j }) ∧
            (∀ (ℓ : Fin k) (t : Fin k → ℝ), (∀ j, 0 < t j) → ∀ lam : ℝ, 0 < lam →
              P_prof ℓ (fun j => lam * t j) = P_prof ℓ t + H.scale * Real.log lam) ∧
            (∀ (ℓ : Fin k) (L : Fin k → ℕ), (∀ j, 0 < L j) →
              Price.eval (some H) (polyMulKObj K ℓ L) ≤
                P_prof ℓ (fun j => (L j : ℝ))) ∧
            (∀ (ℓ : Fin k) (t : Fin k → ℝ), (∀ j, 0 < t j) →
              P_prof ℓ t ≤ H.scale * Real.log (∑ j ∈ Finset.univ.erase ℓ, t j)) ∧
            -- (2b) Concavity of `s ↦ exp(P_prof ℓ (update t i s) / d(i, ℓ))`
            (∀ (i ℓ : Fin k), i ≠ ℓ → ∀ (t : Fin k → ℝ), (∀ j, 0 < t j) →
              ConcaveOn ℝ (Set.Ioi (0 : ℝ))
                (fun s => Real.exp
                  (P_prof ℓ (Function.update t i s) / Price.dist (some H) i ℓ))) ∧
            -- (2c) Asymptotic `c_asymp i ℓ`, intercepts `β i ℓ`, and upper bound `U_{iℓ}`
            (∀ (i ℓ : Fin k), i ≠ ℓ →
              (∀ (t t' : Fin k → ℝ), (∀ j, 0 < t j) → (∀ j, 0 < t' j) →
                (∀ j, j ≠ i → j ≠ ℓ → t j = t' j) → c_asymp i ℓ t = c_asymp i ℓ t') ∧
              (∀ (t : Fin k → ℝ), (∀ j, 0 < t j) → c_asymp i ℓ t = c_asymp ℓ i t) ∧
              (∀ (t t' : Fin k → ℝ), (∀ j, 0 < t j) → (∀ j, t j ≤ t' j) →
                c_asymp i ℓ t ≤ c_asymp i ℓ t') ∧
              ContinuousOn (c_asymp i ℓ) { t : Fin k → ℝ | ∀ j, 0 < t j } ∧
              (∀ (t : Fin k → ℝ), (∀ j, 0 < t j) → ∀ lam : ℝ, 0 < lam →
                c_asymp i ℓ (fun j => lam * t j) =
                  c_asymp i ℓ t +
                    (H.scale - Price.dist (some H) i ℓ) * Real.log lam) ∧
              (∀ (t : Fin k → ℝ), (∀ j, 0 < t j) →
                Tendsto (fun m : ℝ =>
                  P_prof ℓ (Function.update t i m) -
                  Price.dist (some H) i ℓ * Real.log m)
                  atTop (𝓝 (c_asymp i ℓ t))) ∧
              (∀ (t : Fin k → ℝ), (∀ j, 0 < t j) →
                0 ≤ β i ℓ t ∧ β i ℓ t + β ℓ i t ≤ 1 ∧
                P_prof ℓ t ≤ c_asymp i ℓ t +
                  Price.dist (some H) i ℓ *
                    Real.log (t i + β i ℓ t * ∑ j ∈ (Finset.univ.erase i).erase ℓ, t j))) ∧
            -- (2d) Permutation equivariance under price symmetries
            (∀ (σ : Equiv.Perm (Fin k)),
              (∀ X : MME.TensorObj K k, X.t ≠ 0 →
                Price.eval (some H) (relabelObj K σ X) = Price.eval (some H) X) →
              (∀ (ℓ : Fin k) (t : Fin k → ℝ), (∀ j, 0 < t j) →
                P_prof (σ ℓ) (t ∘ σ.symm) = P_prof ℓ t) ∧
              (∀ (i ℓ : Fin k), i ≠ ℓ → ∀ (t : Fin k → ℝ), (∀ j, 0 < t j) →
                c_asymp (σ i) (σ ℓ) (t ∘ σ.symm) = c_asymp i ℓ t)) ∧
            -- (2e) Near-contact rigidity (eq. (eq:near-contact))
            (∀ (a : Fin k → ℝ),
              (∀ i : Fin k, 0 < a i) →
              (∀ i j : Fin k, i ≠ j → Price.dist (some H) i j = a i + a j) →
              let Hk : ℝ := (∑ i : Fin k, (a i)⁻¹)⁻¹
              let DkStar : ℝ := (∑ i : Fin k, a i) - ((k : ℝ) - 2) ^ 2 * Hk
              let u : Fin k → ℝ := fun i => 1 - ((k : ℝ) - 2) * Hk / a i
              ∀ η : ℝ, 0 < η → η < 1 → (∀ i : Fin k, η ≤ u i) →
                ∃ C : ℝ, ∀ i ℓ : Fin k, i ≠ ℓ →
                  |c_asymp i ℓ u - C| ≤ K_rig η * (H.scale - DkStar))) ∧
    -- (3) Explicit `k = 3`, `a = (1, 1, 1/R)` `(0 ↔ 1)`-symmetric bound (Theorem 2.1(2))
    (∀ (K : Type) [Field K] [Infinite K]
      (H : ScalePrice K 3 (by omega)) (R : ℝ),
      (4 : ℝ) ≤ R →
      let a : Fin 3 → ℝ := ![1, 1, 1 / R]
      let H3 : ℝ := (∑ i : Fin 3, (a i)⁻¹)⁻¹
      let D3Star : ℝ := (∑ i : Fin 3, a i) - H3
      let u : Fin 3 → ℝ := fun i => 1 - H3 / a i
      (∀ i j : Fin 3, i ≠ j → Price.dist (some H) i j = a i + a j) →
      (∀ X : MME.TensorObj K 3, X.t ≠ 0 →
        Price.eval (some H) (relabelObj K (Equiv.swap (0 : Fin 3) 1) X) =
          Price.eval (some H) X) →
      H.scale - D3Star ≤ 2 / R ^ 3 →
      ∀ (P_prof : Fin 3 → (Fin 3 → ℝ) → ℝ) (c_asymp : Fin 3 → Fin 3 → (Fin 3 → ℝ) → ℝ),
        (∀ (ℓ : Fin 3) (t : Fin 3 → ℝ), (∀ j, 0 < t j) →
          Tendsto (fun N : ℕ =>
            Price.eval (some H)
              (polyMulKObj K ℓ (fun j => max 1 ⌊(N : ℝ) * t j⌋₊)) -
            H.scale * Real.log (N : ℝ)) atTop (𝓝 (P_prof ℓ t))) →
        (∀ (i ℓ : Fin 3), i ≠ ℓ → ∀ (t : Fin 3 → ℝ), (∀ j, 0 < t j) →
          Tendsto (fun m : ℝ =>
            P_prof ℓ (Function.update t i m) -
            Price.dist (some H) i ℓ * Real.log m)
            atTop (𝓝 (c_asymp i ℓ t))) →
        |c_asymp 1 2 u - c_asymp 0 1 u| ≤ 5 * R * (H.scale - D3Star)) := by
  sorry

end SimpleOmega94
