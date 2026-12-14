-- Prove2me | Theorems.hex_84.hex_b0.Thm_SimpleOmega94_busemann_convexity
-- name    : SimpleOmega94.busemann_convexity
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-14T13:04:05.792966+00:00
-- url     : https://prove2.me/theorems/84b0e1bd-4f1b-56f4-9661-86ef10e5699c
-- title:
--   Convexity, segment rigidity, Busemann convexity, and spectral-space embedding (Proposition 3.2)
-- statement:
--   Prove Proposition 3.2 (convexity, segment rigidity, and spectral-space embedding) over every field $K$:
--
--   1. **Unique segment points:** For every price $P$ on $d \ge 2$ sites, sites $a, b, z, z'$, and $t \in [0, 1]$, if $d_P(a, z) = d_P(a, z') = t d_P(a, b)$ and $d_P(z, b) = d_P(z', b) = (1 - t) d_P(a, b)$, then $d_P(z, z') = 0$.
--   2. **Segment-point persistence:** If prices $H_0$ and $H_1, \dots, H_k$ on $d + 1$ sites satisfy $H_0 \le \sum_{e=1}^k w_e H_e$ ($w_e \ge 0$) on all nonzero tensors supported on the first $d$ sites, and there exist $a, b < d$ such that the last site $y$ lies on $[a, b]$ in $H_0$ ($d_{H_0}(a, y) + d_{H_0}(y, b) = d_{H_0}(a, b)$) with $\sum_e w_e d_{H_e}(a, y) \le d_{H_0}(a, y)$ and $\sum_e w_e d_{H_e}(y, b) \le d_{H_0}(y, b)$, then $H_0(T) \le \sum_e w_e H_e(T)$ for all nonzero tensors $T$ on $d + 1$ sites.
--   3. **Coupled convexity:** If sites $z_1, \dots, z_m$ lie at fractions $t_r \in [0, 1]$ along segments $[a_r, b_r]$ in a price $P$ on $d$ sites, then for every probability law $\mu$ on $\{0, 1\}^m$ with marginals $\mu(x_r = 1) = t_r$ and every nonzero tensor $T$ on $m$ sites,
--   \[
--     P(T; z) \;\le\; \mathbb{E}_{x \sim \mu} P\bigl(T; (x_r ? b_r : a_r)_r\bigr).
--   \]
--   4. **Busemann convexity:** Every complete geodesic spectral space $(X, d, H)$ over $K$ satisfies
--   \[
--     d\bigl([a, b]_t, [a', b']_t\bigr) \;\le\; (1 - t)\, d(a, a') + t\, d(b, b') \qquad (t \in [0, 1]).
--   \]
--   5. **Spectral-space embedding:** Every compatible price system on an arbitrary set $S_0$ (and in particular every finite price $P$ on $d \ge 2$ sites) embeds into a complete geodesic spectral space $(X, d, H)$ over $K$ preserving all finite-tuple prices and pairwise distances.

import Definitions.hex_68.hex_eb.Def_SimpleOmega94_SpectralSpace

set_option autoImplicit false

open BigOperators

namespace SimpleOmega94

/-- **Proposition 3.2 (Convexity, segment rigidity, and spectral-space embedding):**
(0) *Unique segment points:* in any price `P` on `d ≥ 2` sites, any two points `z, z'` lying at
    the same fraction `t ∈ [0, 1]` along the segment `[a, b]` have `P.dist z z' = 0`.
(1) *Segment-point persistence:* if `H₀` on `d + 1` sites is bounded on the first `d` sites by a
    nonnegative linear combination `∑ e, w e * H_e`, and the last site `y` lies on a segment
    `[a, b]` in `H₀` with `∑ e, w e * (H_e e).dist a' y ≤ H₀.dist a' y` and
    `∑ e, w e * (H_e e).dist y b' ≤ H₀.dist y b'`, then `H₀ ≤ ∑ e, w e * H_e` on all nonzero
    tensors on `d + 1` sites.
(2a) *Coupled convexity:* for any `m` moving legs with `z_r` at fraction `t_r ∈ [0, 1]` along
     `[a_r, b_r]` and any probability law `μ` on `Fin m → Bool` with marginals `t_r`,
     `P.eval (relabelObj K z T) ≤ ∑ x, μ x * P.eval (relabelObj K (fun r => if x r then b r else a r) T)`.
(2b) *Busemann convexity:* every `SpectralSpace K` obeys
     `dist (X.seg a b t) (X.seg a' b' t) ≤ (1 - t) * dist a a' + t * dist b b'`.
(2c) *Spectral-space embedding:* every compatible family of prices on an arbitrary type `S₀`
     (and in particular every finite price `P : Price K d hd`) embeds into a complete geodesic
     `SpectralSpace K` preserving all finite-tuple prices and pairwise distances. -/
theorem busemann_convexity :
    -- (0) Unique segment points
    (∀ (K : Type) [Field K] {d : ℕ} (hd : 1 < d) (P : Price K d hd)
        (a b z z' : Fin d) (t : ℝ),
      0 ≤ t → t ≤ 1 →
      P.dist a z = t * P.dist a b →
      P.dist z b = (1 - t) * P.dist a b →
      P.dist a z' = t * P.dist a b →
      P.dist z' b = (1 - t) * P.dist a b →
      P.dist z z' = 0) ∧
    -- (1) Segment-point persistence
    (∀ (K : Type) [Field K] {d k : ℕ} (hd : 1 < d)
        (w : Fin k → ℝ) (H₀ : Price K (d + 1) (by omega))
        (H_e : Fin k → Price K (d + 1) (by omega)),
      (∀ e : Fin k, 0 ≤ w e) →
      (∀ X : MME.TensorObj K d, X.t ≠ 0 →
        H₀.eval (relabelObj K (Fin.castAdd 1) X) ≤
          ∑ e : Fin k, w e * (H_e e).eval (relabelObj K (Fin.castAdd 1) X)) →
      (∃ a b : Fin d,
        let a' : Fin (d + 1) := Fin.castAdd 1 a
        let b' : Fin (d + 1) := Fin.castAdd 1 b
        let y : Fin (d + 1) := Fin.last d
        H₀.dist a' y + H₀.dist y b' = H₀.dist a' b' ∧
        (∑ e : Fin k, w e * (H_e e).dist a' y) ≤ H₀.dist a' y ∧
        (∑ e : Fin k, w e * (H_e e).dist y b') ≤ H₀.dist y b') →
      ∀ T : MME.TensorObj K (d + 1), T.t ≠ 0 →
        H₀.eval T ≤ ∑ e : Fin k, w e * (H_e e).eval T) ∧
    -- (2a) Coupled convexity
    (∀ (K : Type) [Field K] {d m : ℕ} (hd : 1 < d) (P : Price K d hd)
        (a b z : Fin m → Fin d) (t : Fin m → ℝ) (μ : (Fin m → Bool) → ℝ),
      (∀ r : Fin m, 0 ≤ t r ∧ t r ≤ 1) →
      (∀ r : Fin m, P.dist (a r) (z r) = t r * P.dist (a r) (b r) ∧
        P.dist (z r) (b r) = (1 - t r) * P.dist (a r) (b r)) →
      (∀ x : Fin m → Bool, 0 ≤ μ x) →
      (∑ x : Fin m → Bool, μ x) = 1 →
      (∀ r : Fin m,
        (∑ x ∈ Finset.univ.filter (fun x : Fin m → Bool => x r = true), μ x) = t r) →
      ∀ T : MME.TensorObj K m, T.t ≠ 0 →
        P.eval (relabelObj K z T) ≤
          ∑ x : Fin m → Bool,
            μ x * P.eval (relabelObj K (fun r => if x r then b r else a r) T)) ∧
    -- (2b) Busemann convexity in every `SpectralSpace K`
    (∀ (K : Type) [Field K] (X : SpectralSpace K) (a b a' b' : X.carrier) (t : ℝ),
      0 ≤ t → t ≤ 1 →
      dist (X.seg a b t) (X.seg a' b' t) ≤ (1 - t) * dist a a' + t * dist b b') ∧
    -- (2c-i) Embedding any compatible price system into a complete geodesic `SpectralSpace K`
    (∀ (K : Type) [Field K] (S₀ : Type)
        (P : ∀ {d : ℕ} (hd : 1 < d), (Fin d → S₀) → Price K d hd),
      (∀ {d d' : ℕ} (hd : 1 < d) (hd' : 1 < d') (f : Fin d → Fin d')
          (x : Fin d' → S₀) (T : MME.TensorObj K d),
        T.t ≠ 0 → (P hd (x ∘ f)).eval T = (P hd' x).eval (relabelObj K f T)) →
      ∃ (X : SpectralSpace K) (ι : S₀ → X.carrier),
        ∀ {d : ℕ} (hd : 1 < d) (x : Fin d → S₀) (T : MME.TensorObj K d),
          T.t ≠ 0 → (X.price hd (ι ∘ x)).eval T = (P hd x).eval T) ∧
    -- (2c-ii) Embedding any finite price `P : Price K d hd` into a complete geodesic `SpectralSpace K`
    (∀ (K : Type) [Field K] {d : ℕ} (hd : 1 < d) (P : Price K d hd),
      ∃ (X : SpectralSpace K) (ι : Fin d → X.carrier),
        (∀ T : MME.TensorObj K d, T.t ≠ 0 → (X.price hd ι).eval T = P.eval T) ∧
        (∀ i j : Fin d, dist (ι i) (ι j) = P.dist i j)) := by
  sorry

end SimpleOmega94
