-- Prove2me | Theorems.hex_72.hex_84.Thm_SimpleOmega94_price_basics
-- name    : SimpleOmega94.price_basics
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-14T10:11:30.852953+00:00
-- url     : https://prove2.me/theorems/7284ad99-3075-5253-b57d-b3ccad29b81e
-- title:
--   Basic properties of prices (Lemma 1.3)
-- statement:
--   Let $K$ be a field and $d \ge 2$. A *price* $P$ on $d$ sites over $K$ is either the degenerate identically-zero price (scale $D = 0$) or a positive-scale price $H(X) = D \ln \varphi(X)$ determined by a scale $D > 0$ and a point $\varphi$ in Strassen's asymptotic spectrum of order-$d$ tensors over $K$. Prove the following foundational properties (Section 1.1 & Lemma 1.3):
--
--   1. **Price algebra, sum bound, direct-sum identity, and edge pseudometric:** Every price $P$ of scale $D \ge 0$ satisfies $P(X) \ge 0$ on nonzero tensors, restriction monotonicity, Kronecker additivity $P(X \otimes Y) = P(X) + P(Y)$ and $P(X^{\otimes n}) = n P(X)$, diagonal normalization $P(\Delta_d(q)) = D \ln q$ ($q \ge 1$), the finite sum bound $P(\sum_{j=1}^m T_j) \le \max_j P(T_j) + D \ln m$, the exact direct-sum identity $H(X \oplus Y) = D \ln(e^{H(X)/D} + e^{H(Y)/D})$ when $D > 0$, and $d_P(i, j) := P(E_{ij}(2)) / \ln 2$ defines a symmetric pseudometric on $\{1, \dots, d\}$ bounded by $D$ with $P(E_{ij}(q)) = d_P(i, j) \ln q$ for all $q \ge 1$.
--   2. **Relabeling and subset restriction:** For any map $f : \{1, \dots, d'\} \to \{1, \dots, d\}$ ($d, d' \ge 2$), pulling back $P$ along mode relabeling/grouping yields a price $P'$ on $d'$ sites of scale $\le D$ with $P'(X) = P(f_* X)$ on all nonzero $X$.
--   3. **Field extension:** Along any field homomorphism $\sigma : K \to L$, every price $P$ over $K$ extends to a price $P_L$ over $L$ of the same scale $D$ agreeing on all base-changed coordinate tensors.
--   4. **Zariski closure and polynomial degeneration:** For any polynomial tensor family $T(a)$ on $K^m$ and $r \in \mathbb{R}$, the sublevel set $\{a \in K^m : T(a) = 0 \text{ or } P(T(a)) \le r\}$ is Zariski-closed. Consequently, over an infinite field $K$, if a $1$-parameter polynomial family $T(\varepsilon)$ satisfies $T(\varepsilon) \le X$ for all $\varepsilon \neq 0$ and $T(0) \neq 0$, then $P(T(0)) \le P(X)$.
--   5. **Rescaling and ultrafilter compactness:** For any $c > 0$, $c P$ is a price of scale $c D$; and any family of prices with scales bounded by $M \ge 0$ converges along any ultrafilter to a price of scale $\le M$ on scales and on all nonzero tensors.

import Definitions.hex_68.hex_eb.Def_SimpleOmega94_SpectralSpace
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Order.Filter.Ultrafilter.Basic
import Mathlib.Topology.Basic

set_option autoImplicit false

open Filter Topology BigOperators PiTensorProduct

namespace SimpleOmega94

/-- **Basic properties of prices (Section 1.1 & Lemma 1.3):**
(1) Algebra of prices (`eval ≥ 0`, monotonicity, Kronecker additivity, powers, diagonal value,
    direct-sum identity, sum bound, and edge pseudometric `Price.dist`),
(2) Relabeling / subset restriction along any `f : Fin d' → Fin d` (Lemma 1.3(1)),
(3) Field-extension preservation via `coordTensor` (Lemma 1.3(2)),
(4) Zariski closure of sublevel sets and 1-parameter polynomial degeneration over infinite fields
    (Lemma 1.3(3)),
(5) Positive rescaling and ultrafilter compactness of bounded-scale prices (Lemma 1.3(4)). -/
theorem price_basics :
    -- (1a) Price algebra & sum bound
    (∀ (K : Type) [Field K] {d : ℕ} (hd : 1 < d) (P : Price K d hd),
      0 ≤ P.scale ∧
      (∀ X : MME.TensorObj K d, X.t ≠ 0 → 0 ≤ P.eval X) ∧
      (∀ X Y : MME.TensorObj K d, MME.TensorObj.Restrict X Y → X.t ≠ 0 → P.eval X ≤ P.eval Y) ∧
      (∀ X Y : MME.TensorObj K d, X.t ≠ 0 → Y.t ≠ 0 →
        P.eval (MME.TensorObj.kron X Y) = P.eval X + P.eval Y) ∧
      (∀ (X : MME.TensorObj K d) (n : ℕ), X.t ≠ 0 →
        P.eval (kronPow X n) = (n : ℝ) * P.eval X) ∧
      (∀ q : ℕ, 0 < q → P.eval (MME.TensorObj.diagObj K d q) = P.scale * Real.log (q : ℝ)) ∧
      (∀ (n : Fin d → ℕ) {m : ℕ}, 0 < m →
        ∀ (f : Fin m → PiTensorProduct K (finSpace K n)) (B : ℝ),
        (∑ j : Fin m, f j) ≠ 0 →
        (∀ j : Fin m, f j ≠ 0 → P.eval (mkFinObj K n (f j)) ≤ B) →
        P.eval (mkFinObj K n (∑ j : Fin m, f j)) ≤ B + P.scale * Real.log (m : ℝ))) ∧
    -- (1b) Direct-sum identity for positive-scale prices
    (∀ (K : Type) [Field K] {d : ℕ} (hd : 1 < d) (H : ScalePrice K d hd)
        (X Y : MME.TensorObj K d), X.t ≠ 0 → Y.t ≠ 0 →
      Price.eval (some H) (MME.TensorObj.add X Y) =
        H.scale * Real.log (Real.exp (Price.eval (some H) X / H.scale) +
          Real.exp (Price.eval (some H) Y / H.scale))) ∧
    -- (1c) Edge pseudometric `Price.dist`
    (∀ (K : Type) [Field K] {d : ℕ} (hd : 1 < d) (P : Price K d hd),
      (∀ i : Fin d, P.dist i i = 0) ∧
      (∀ i j : Fin d, 0 ≤ P.dist i j) ∧
      (∀ i j : Fin d, P.dist i j = P.dist j i) ∧
      (∀ i j k : Fin d, P.dist i k ≤ P.dist i j + P.dist j k) ∧
      (∀ i j : Fin d, P.dist i j ≤ P.scale) ∧
      (∀ (i j : Fin d) (q : ℕ), 0 < q →
        P.eval (edgeObj K d i j q) = P.dist i j * Real.log (q : ℝ))) ∧
    -- (2) Relabeling / subset restriction (Lemma 1.3(1))
    (∀ (K : Type) [Field K] {d d' : ℕ} (hd : 1 < d) (hd' : 1 < d')
        (f : Fin d' → Fin d) (P : Price K d hd),
      ∃ P' : Price K d' hd', P'.scale ≤ P.scale ∧
        ∀ X : MME.TensorObj K d', X.t ≠ 0 → P'.eval X = P.eval (relabelObj K f X)) ∧
    -- (3) Field extension (Lemma 1.3(2))
    (∀ (K L : Type) [Field K] [Field L] (σ : K →+* L) {d : ℕ} (hd : 1 < d)
        (P : Price K d hd),
      ∃ P_L : Price L d hd, P_L.scale = P.scale ∧
        ∀ (n : Fin d → ℕ) (c : (∀ s : Fin d, Fin (n s)) → K),
          (coordTensor K n c).t ≠ 0 →
          P_L.eval (coordTensor L n (σ ∘ c)) = P.eval (coordTensor K n c)) ∧
    -- (4a) Zariski closure of sublevel sets (Lemma 1.3(3))
    (∀ (K : Type) [Field K] {d m : ℕ} (hd : 1 < d) (P : Price K d hd)
        (n : Fin d → ℕ) (c : (∀ s : Fin d, Fin (n s)) → MvPolynomial (Fin m) K)
        (r : ℝ) (a₀ : Fin m → K),
      let T (a : Fin m → K) : MME.TensorObj K d :=
        coordTensor K n (fun idx => MvPolynomial.eval a (c idx))
      let Z : Set (Fin m → K) := { a | (T a).t = 0 ∨ P.eval (T a) ≤ r }
      (T a₀).t ≠ 0 →
      (∀ g : MvPolynomial (Fin m) K,
        (∀ a ∈ Z, MvPolynomial.eval a g = 0) → MvPolynomial.eval a₀ g = 0) →
      P.eval (T a₀) ≤ r) ∧
    -- (4b) Polynomial degeneration over infinite fields (Lemma 1.3(3))
    (∀ (K : Type) [Field K] [Infinite K] {d : ℕ} (hd : 1 < d) (P : Price K d hd)
        (n : Fin d → ℕ) (c : (∀ s : Fin d, Fin (n s)) → Polynomial K)
        (X : MME.TensorObj K d),
      X.t ≠ 0 →
      (coordTensor K n (fun idx => (c idx).eval 0)).t ≠ 0 →
      (∀ ε : K, ε ≠ 0 →
        MME.TensorObj.Restrict (coordTensor K n (fun idx => (c idx).eval ε)) X) →
      P.eval (coordTensor K n (fun idx => (c idx).eval 0)) ≤ P.eval X) ∧
    -- (5) Rescaling & ultrafilter compactness (Lemma 1.3(4))
    (∀ (K : Type) [Field K] {d : ℕ} (hd : 1 < d) (P : Price K d hd)
        (c : ℝ) (hc : 0 < c) (X : MME.TensorObj K d),
      (P.rescale c hc).scale = c * P.scale ∧ (P.rescale c hc).eval X = c * P.eval X) ∧
    (∀ (K : Type) [Field K] {d : ℕ} (hd : 1 < d) {ι : Type} (u : Ultrafilter ι)
        (P : ι → Price K d hd) (M : ℝ), 0 ≤ M → (∀ i, (P i).scale ≤ M) →
      ∃ P_lim : Price K d hd,
        P_lim.scale ≤ M ∧
        Tendsto (fun i => (P i).scale) u (𝓝 P_lim.scale) ∧
        ∀ X : MME.TensorObj K d, X.t ≠ 0 →
          Tendsto (fun i => (P i).eval X) u (𝓝 (P_lim.eval X))) := by
  sorry

end SimpleOmega94
