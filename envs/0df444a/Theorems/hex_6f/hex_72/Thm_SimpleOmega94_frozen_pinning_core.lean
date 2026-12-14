-- Prove2me | Theorems.hex_6f.hex_72.Thm_SimpleOmega94_frozen_pinning_core
-- name    : SimpleOmega94.frozen_pinning_core
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-14T18:56:52.058693+00:00
-- url     : https://prove2.me/theorems/6f72c0d4-1751-5535-8fa4-1af758be2270
-- title:
--   Strong-Convexity Pinning Inequality and Simultaneous Valued Minimizers
-- statement:
--   Let $F$ be a field embedded via $\iota : F \hookrightarrow K$ into the valuation ring $\mathcal{O} = \{x \in K : \nu(x) \ge 0\}$ of a $\mathbb{Q}$-valued field $(K, \nu, t^{\mathbb{Q}})$. Assume the convexity and embedding properties `hBusProp` of spectral spaces (`busemann_convexity`) together with the valued-price extension and amalgamation properties `hValExt` (`frozen_valued_ext`). Fix a scale $D > 0$, site count $d \ge 2$, and a scale-$D$ valued price $p$ on $d$ sites.
--
--   Then for every site $o \in \mathrm{Fin}\,d$ and every family of nonzero $(d+1)$-site tensors $U_k$ with perturbed test tensors $V_k := U_k \otimes (\langle 1 \rangle \oplus E_{o, y}(2))$:
--
--   1. **Strong-convexity pinning inequality:** For every scale-$D$ valued-price extension $Q$ of $p$ to $d + 2$ sites (with two extra sites $y_1, y_2$) and any $F$-tensor $T$ on $d + 2$ sites, the strong midpoint convexity of $f_D(r) = D \log(1 + 2^{r/D})$ gives the pinning defect bound with constant $c_D = (\log 2)^2 / (40 D)$:
--      $$
--      c_D \, \min\!\bigl(D,\, Q.\mathrm{dist}(y_1, y_2)\bigr)^2 \;\le\; \bigl(Q(V_1) - \beta_{\mathrm{val}}(p; V_1)\bigr) + \bigl(Q(V_2) - \beta_{\mathrm{val}}(p; V_2)\bigr).
--      $$
--   2. **Simultaneous minimizer existence:** For every finite tuple $(V_0, \dots, V_{r-1})$ of nonzero $(d+1)$-site tensors, there exists a scale-$D$ valued-price extension $Q$ of $p$ to $d + r$ sites simultaneously attaining $Q(V_k) = \beta_{\mathrm{val}}(p; V_k)$ on every extra site $k \in \mathrm{Fin}\,r$.
--   3. **$C_T / n$ asymptotic approximation:** For every $F$-tensor $T$ on $d + r$ sites, there exists $C_T \ge 0$ such that for all $n \ge 1$ and $W := \bigotimes_k V_k$,
--      $$
--      Q(T) - \frac{C_T}{n} \;\le\; \beta_{\mathrm{val}}(p; W^{\otimes n} \otimes T) - n \sum_{k=0}^{r-1} \beta_{\mathrm{val}}(p; V_k) \;\le\; Q(T).
--      $$
--   4. **Compatibility along reindexings:** The induced $F$-prices of simultaneous minimizers are uniquely determined on all nonzero $F$-tensors and strictly compatible with relabeling along every map $f : \mathrm{Fin}\,r \to \mathrm{Fin}\,r'$.
--
--   This theorem encapsulates the core metric-rigidity mechanism of Lemma 4.2(2): strong convexity of $f_D$ uniquely pins the spectral position of every extra site $y_k$, yielding a well-defined compatible system of $F$-prices.

import Definitions.hex_68.hex_eb.Def_SimpleOmega94_SpectralSpace
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Rat.Defs
import Mathlib.Order.WithBot
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Logic.Equiv.Fin.Basic

set_option autoImplicit false

open BigOperators

namespace SimpleOmega94

/-- **Pinning inequality, simultaneous minimizer, `C_T / n` estimate, and compatibility (helper for Lemma 4.2(2)):**
Over a field `F` embedded via `ι : F →+* K` into the valuation ring `O = {x | 0 ≤ ν x}` of a
`ℚ`-valued field `(K, ν, tPow)`, assuming the convexity/embedding properties `hBusProp` from
`busemann_convexity` and the valued-price extension/amalgamation properties `hValExt` from
`frozen_valued_ext`, every scale-`D` valued price `p` on `d ≥ 2` sites satisfies:
1. Strong-convexity pinning inequality for `V = U ⊗ (⟨1⟩ ⊕ E_{o,y}(2))` with constant
   `c_D = (log 2)^2 / (40 D)`.
2. Existence of a simultaneous minimizer `Q` on `d + r` sites attaining `betaVal p (V_k)` on each
   site `k : Fin r`.
3. The `C_T / n` approximation `Q(T) - C_T / n ≤ betaVal p (W^{⊗ n} ⊗ T) - n ∑_k betaVal p (V_k) ≤ Q(T)`.
4. Compatibility of simultaneous minimizers on `F`-tensors along any reindexing `f : Fin r → Fin r'`. -/
theorem frozen_pinning_core :
    ∀ (F : Type) [Field F] (K : Type) [Field K]
      (ι : F →+* K)
      (ν : K → WithTop ℚ)
      (_hν_zero : ν 0 = ⊤)
      (_hν_eq_top : ∀ x : K, ν x = ⊤ ↔ x = 0)
      (_hν_mul : ∀ x y : K, ν (x * y) = ν x + ν y)
      (_hν_add : ∀ x y : K, min (ν x) (ν y) ≤ ν (x + y))
      (_hν_neg : ∀ x : K, ν (-x) = ν x)
      (tPow : ℚ → K)
      (_hν_tPow : ∀ q : ℚ, ν (tPow q) = ↑q)
      (_hιO : ∀ a : F, (0 : WithTop ℚ) ≤ ν (ι a))
      (D : ℝ) (_hD : 0 < D) {d : ℕ} (hd : 1 < d),
      let O : Set K := { x : K | (0 : WithTop ℚ) ≤ ν x }
      let kronCoord {k : ℕ} {n₁ n₂ : Fin k → ℕ}
          (c₁ : (∀ s, Fin (n₁ s)) → K) (c₂ : (∀ s, Fin (n₂ s)) → K) :
          (∀ s, Fin (n₁ s * n₂ s)) → K :=
        fun idx =>
          c₁ (fun s => (finProdFinEquiv.symm (idx s)).1) *
          c₂ (fun s => (finProdFinEquiv.symm (idx s)).2)
      let kronPowCoord {k : ℕ} {dims : Fin k → ℕ}
          (c : (∀ s, Fin (dims s)) → K) : ∀ m : ℕ, (∀ s, Fin (dims s ^ m)) → K :=
        Nat.rec (motive := fun m => (∀ s, Fin (dims s ^ m)) → K)
          (fun _ => 1) (fun _ ih => kronCoord ih c)
      let addCoord {k : ℕ} {n₁ n₂ : Fin k → ℕ}
          (c₁ : (∀ s, Fin (n₁ s)) → K) (c₂ : (∀ s, Fin (n₂ s)) → K) :
          (∀ s, Fin (n₁ s + n₂ s)) → K :=
        fun idx =>
          if h1 : ∀ s, (idx s).1 < n₁ s then
            c₁ (fun s => ⟨(idx s).1, h1 s⟩)
          else if h2 : ∀ s, n₁ s ≤ (idx s).1 then
            c₂ (fun s => ⟨(idx s).1 - n₁ s, Nat.sub_lt_left_of_lt_add (h2 s) (idx s).2⟩)
          else 0
      let diagCoord {k : ℕ} (q : ℕ) : (∀ _ : Fin k, Fin q) → K :=
        fun idx => if ∀ s t : Fin k, idx s = idx t then 1 else 0
      let closeCoord {d' m : ℕ} {dims : Fin (d' + m) → ℕ}
          (c : (∀ s : Fin (d' + m), Fin (dims s)) → K)
          (ξ : ∀ r : Fin m, Fin (dims (Fin.natAdd d' r)) → K) :
          (∀ i : Fin d', Fin (dims (Fin.castAdd m i))) → K :=
        fun idx_d =>
          ∑ idx_m : (∀ r : Fin m, Fin (dims (Fin.natAdd d' r))),
            c (Fin.addCases (motive := fun s => Fin (dims s)) idx_d idx_m) *
            ∏ r : Fin m, ξ r (idx_m r)
      let padRightDims {d' m : ℕ} (n : Fin d' → ℕ) : Fin (d' + m) → ℕ :=
        Fin.addCases n (fun _ => 1)
      let padRightEntry {d' m : ℕ} {n : Fin d' → ℕ} (c : (∀ s : Fin d', Fin (n s)) → K) :
          (∀ s : Fin (d' + m), Fin (padRightDims n s)) → K :=
        fun idx => c (fun i => Fin.cast (Fin.addCases_left i) (idx (Fin.castAdd m i)))
      let padMidDims {d' a b : ℕ} (n : Fin (d' + b) → ℕ) : Fin (d' + a + b) → ℕ :=
        Fin.addCases (Fin.addCases (fun i => n (Fin.castAdd b i)) (fun _ => 1))
          (fun j => n (Fin.natAdd d' j))
      let padMidEntry {d' a b : ℕ} {n : Fin (d' + b) → ℕ} (c : (∀ s : Fin (d' + b), Fin (n s)) → K) :
          (∀ s : Fin (d' + a + b), Fin (padMidDims (a := a) n s)) → K :=
        fun idx =>
          c (Fin.addCases (motive := fun s => Fin (n s))
            (fun i => Fin.cast ((Fin.addCases_left (Fin.castAdd a i)).trans (Fin.addCases_left i))
              (idx (Fin.castAdd b (Fin.castAdd a i))))
            (fun j => Fin.cast (Fin.addCases_right j) (idx (Fin.natAdd (d' + a) j))))
      let IsValPrice {k : ℕ} (q : ∀ (n : Fin k → ℕ), ((∀ s : Fin k, Fin (n s)) → K) → ℝ) : Prop :=
        (∀ (n₁ n₂ : Fin k → ℕ) (c₁ : (∀ s, Fin (n₁ s)) → K) (c₂ : (∀ s, Fin (n₂ s)) → K),
          (∃ idx, c₁ idx ≠ 0) →
          (∃ M : ∀ s : Fin k, Fin (n₁ s) → Fin (n₂ s) → K,
            (∀ s i j, M s i j ∈ O) ∧
            ∀ idx₁, c₁ idx₁ = ∑ idx₂, c₂ idx₂ * ∏ s, M s (idx₁ s) (idx₂ s)) →
          q n₁ c₁ ≤ q n₂ c₂) ∧
        (∀ (n₁ n₂ : Fin k → ℕ) (c₁ : (∀ s, Fin (n₁ s)) → K) (c₂ : (∀ s, Fin (n₂ s)) → K),
          (∃ idx, c₁ idx ≠ 0) → (∃ idx, c₂ idx ≠ 0) →
          q (fun s => n₁ s * n₂ s) (kronCoord c₁ c₂) = q n₁ c₁ + q n₂ c₂) ∧
        (∀ (n₁ n₂ : Fin k → ℕ) (c₁ : (∀ s, Fin (n₁ s)) → K) (c₂ : (∀ s, Fin (n₂ s)) → K),
          (∃ idx, c₁ idx ≠ 0) → (∃ idx, c₂ idx ≠ 0) →
          q (fun s => n₁ s + n₂ s) (addCoord c₁ c₂) =
            D * Real.log (Real.exp (q n₁ c₁ / D) + Real.exp (q n₂ c₂ / D))) ∧
        (∀ r : ℕ, 0 < r → q (fun _ => r) (diagCoord r) = D * Real.log (r : ℝ)) ∧
        (∀ (a : K) (r : ℚ), ν a = ↑r →
          ∀ (n : Fin k → ℕ) (c : (∀ s, Fin (n s)) → K), (∃ idx, c idx ≠ 0) →
          q n (fun idx => a * c idx) = q n c - (r : ℝ))
      let ExtendsVal {d' m : ℕ}
          (p₀ : ∀ (n : Fin d' → ℕ), ((∀ s : Fin d', Fin (n s)) → K) → ℝ)
          (q : ∀ (n : Fin (d' + m) → ℕ), ((∀ s : Fin (d' + m), Fin (n s)) → K) → ℝ) : Prop :=
        ∀ (n : Fin d' → ℕ) (c : (∀ s : Fin d', Fin (n s)) → K),
          (∃ idx, c idx ≠ 0) → q (padRightDims n) (padRightEntry c) = p₀ n c
      let betaVal {d' m : ℕ}
          (p₀ : ∀ (n : Fin d' → ℕ), ((∀ s : Fin d', Fin (n s)) → K) → ℝ)
          (dims : Fin (d' + m) → ℕ) (c : (∀ s : Fin (d' + m), Fin (dims s)) → K) : ℝ :=
        sSup { r : ℝ | ∃ (n_pow : ℕ) (_ : 0 < n_pow)
          (ξ : ∀ j : Fin m, Fin (dims (Fin.natAdd d' j) ^ n_pow) → K),
          (∀ j i, ξ j i ∈ O) ∧
          (∃ idx_d, closeCoord (kronPowCoord c n_pow) ξ idx_d ≠ 0) ∧
          r = p₀ (fun i => dims (Fin.castAdd m i) ^ n_pow)
                (closeCoord (kronPowCoord c n_pow) ξ) / (n_pow : ℝ) }
      ∀ (_hBusProp :
          (∀ {d' : ℕ} (hd' : 1 < d') (P : Price F d' hd')
              (a b z z' : Fin d') (t : ℝ),
            0 ≤ t → t ≤ 1 →
            P.dist a z = t * P.dist a b →
            P.dist z b = (1 - t) * P.dist a b →
            P.dist a z' = t * P.dist a b →
            P.dist z' b = (1 - t) * P.dist a b →
            P.dist z z' = 0) ∧
          (∀ {d' k : ℕ} (hd' : 1 < d')
              (w : Fin k → ℝ) (H₀ : Price F (d' + 1) (by omega))
              (H_e : Fin k → Price F (d' + 1) (by omega)),
            (∀ e : Fin k, 0 ≤ w e) →
            (∀ X : MME.TensorObj F d', X.t ≠ 0 →
              H₀.eval (relabelObj F (Fin.castAdd 1) X) ≤
                ∑ e : Fin k, w e * (H_e e).eval (relabelObj F (Fin.castAdd 1) X)) →
            (∃ a b : Fin d',
              let a' : Fin (d' + 1) := Fin.castAdd 1 a
              let b' : Fin (d' + 1) := Fin.castAdd 1 b
              let y : Fin (d' + 1) := Fin.last d'
              H₀.dist a' y + H₀.dist y b' = H₀.dist a' b' ∧
              (∑ e : Fin k, w e * (H_e e).dist a' y) ≤ H₀.dist a' y ∧
              (∑ e : Fin k, w e * (H_e e).dist y b') ≤ H₀.dist y b') →
            ∀ T : MME.TensorObj F (d' + 1), T.t ≠ 0 →
              H₀.eval T ≤ ∑ e : Fin k, w e * (H_e e).eval T) ∧
          (∀ {d' m : ℕ} (hd' : 1 < d') (P : Price F d' hd')
              (a b z : Fin m → Fin d') (t : Fin m → ℝ) (μ : (Fin m → Bool) → ℝ),
            (∀ r : Fin m, 0 ≤ t r ∧ t r ≤ 1) →
            (∀ r : Fin m, P.dist (a r) (z r) = t r * P.dist (a r) (b r) ∧
              P.dist (z r) (b r) = (1 - t r) * P.dist (a r) (b r)) →
            (∀ x : Fin m → Bool, 0 ≤ μ x) →
            (∑ x : Fin m → Bool, μ x) = 1 →
            (∀ r : Fin m,
              (∑ x ∈ Finset.univ.filter (fun x : Fin m → Bool => x r = true), μ x) = t r) →
            ∀ T : MME.TensorObj F m, T.t ≠ 0 →
              P.eval (relabelObj F z T) ≤
                ∑ x : Fin m → Bool,
                  μ x * P.eval (relabelObj F (fun r => if x r then b r else a r) T)) ∧
          (∀ (X : SpectralSpace F) (a b a' b' : X.carrier) (t : ℝ),
            0 ≤ t → t ≤ 1 →
            dist (X.seg a b t) (X.seg a' b' t) ≤ (1 - t) * dist a a' + t * dist b b') ∧
          (∀ (S₀ : Type)
              (P : ∀ {d' : ℕ} (hd' : 1 < d'), (Fin d' → S₀) → Price F d' hd'),
            (∀ {d₁ d₂ : ℕ} (hd₁ : 1 < d₁) (hd₂ : 1 < d₂) (f : Fin d₁ → Fin d₂)
                (x : Fin d₂ → S₀) (T : MME.TensorObj F d₁),
              T.t ≠ 0 → (P hd₁ (x ∘ f)).eval T = (P hd₂ x).eval (relabelObj F f T)) →
            ∃ (X : SpectralSpace F) (ι₀ : S₀ → X.carrier),
              ∀ {d' : ℕ} (hd' : 1 < d') (x : Fin d' → S₀) (T : MME.TensorObj F d'),
                T.t ≠ 0 → (X.price hd' (ι₀ ∘ x)).eval T = (P hd' x).eval T) ∧
          (∀ {d' : ℕ} (hd' : 1 < d') (P : Price F d' hd'),
            ∃ (X : SpectralSpace F) (ι₀ : Fin d' → X.carrier),
              (∀ T : MME.TensorObj F d', T.t ≠ 0 → (X.price hd' ι₀).eval T = P.eval T) ∧
              (∀ i j : Fin d', dist (ι₀ i) (ι₀ j) = P.dist i j)))
        (_hValExt :
          ∀ {d₀ : ℕ}, 0 < d₀ →
            ∀ (p₀ : ∀ (n : Fin d₀ → ℕ), ((∀ s : Fin d₀, Fin (n s)) → K) → ℝ),
              IsValPrice p₀ →
              (∀ (m : ℕ) (dims : Fin (d₀ + m) → ℕ) (c : (∀ s, Fin (dims s)) → K),
                (∃ idx, c idx ≠ 0) →
                ∃ q : ∀ (n : Fin (d₀ + m) → ℕ), ((∀ s : Fin (d₀ + m), Fin (n s)) → K) → ℝ,
                  IsValPrice q ∧ ExtendsVal p₀ q ∧ q dims c = betaVal p₀ dims c) ∧
              (∀ (m k : ℕ) (w : Fin k → ℝ)
                  (q_e : Fin k → ∀ (n : Fin (d₀ + m) → ℕ), ((∀ s : Fin (d₀ + m), Fin (n s)) → K) → ℝ),
                (∀ e : Fin k, 0 ≤ w e) →
                (∀ e : Fin k, IsValPrice (q_e e)) →
                (∀ (n : Fin d₀ → ℕ) (c : (∀ s, Fin (n s)) → K), (∃ idx, c idx ≠ 0) →
                  p₀ n c ≤ ∑ e : Fin k, w e * q_e e (padRightDims n) (padRightEntry c)) →
                ∃ q : ∀ (n : Fin (d₀ + m) → ℕ), ((∀ s : Fin (d₀ + m), Fin (n s)) → K) → ℝ,
                  IsValPrice q ∧ ExtendsVal p₀ q ∧
                  ∀ (n : Fin (d₀ + m) → ℕ) (c : (∀ s, Fin (n s)) → K), (∃ idx, c idx ≠ 0) →
                    q n c ≤ ∑ e : Fin k, w e * q_e e n c) ∧
              (∀ (a b : ℕ)
                  (q₁ : ∀ (n : Fin (d₀ + a) → ℕ), ((∀ s : Fin (d₀ + a), Fin (n s)) → K) → ℝ)
                  (q₂ : ∀ (n : Fin (d₀ + b) → ℕ), ((∀ s : Fin (d₀ + b), Fin (n s)) → K) → ℝ),
                IsValPrice q₁ → IsValPrice q₂ → ExtendsVal p₀ q₁ → ExtendsVal p₀ q₂ →
                ∃ q : ∀ (n : Fin (d₀ + a + b) → ℕ), ((∀ s : Fin (d₀ + a + b), Fin (n s)) → K) → ℝ,
                  IsValPrice q ∧ ExtendsVal q₁ q ∧
                  ∀ (n : Fin (d₀ + b) → ℕ) (c : (∀ s, Fin (n s)) → K), (∃ idx, c idx ≠ 0) →
                    q (padMidDims (a := a) n) (padMidEntry (a := a) c) ≤ q₂ n c))
        (p : ∀ (n : Fin d → ℕ), ((∀ s : Fin d, Fin (n s)) → K) → ℝ),
        IsValPrice p →
        let cD : ℝ := (Real.log 2) ^ 2 / (40 * D)
        let padSiteDims {r : ℕ} (k : Fin r) (n : Fin (d + 1) → ℕ) : Fin (d + r) → ℕ :=
          Fin.addCases (fun i => n (Fin.castAdd 1 i)) (fun j => if j = k then n (Fin.last d) else 1)
        let padSiteEntry {r : ℕ} (k : Fin r) {n : Fin (d + 1) → ℕ}
            (c : (∀ s : Fin (d + 1), Fin (n s)) → K) :
            (∀ s : Fin (d + r), Fin (padSiteDims k n s)) → K :=
          fun idx =>
            c (Fin.lastCases (motive := fun s => Fin (n s))
              (Fin.cast ((Fin.addCases_right k).trans (if_pos rfl)) (idx (Fin.natAdd d k)))
              (fun i => Fin.cast (Fin.addCases_left i) (idx (Fin.castAdd r i))))
        let eoyDims (o : Fin d) : Fin (d + 1) → ℕ :=
          fun s => 1 + (if s = Fin.castAdd 1 o ∨ s = Fin.last d then 2 else 1)
        let eoyCoord (o : Fin d) : (∀ s : Fin (d + 1), Fin (eoyDims o s)) → K :=
          addCoord (k := d + 1) (n₁ := fun _ => 1)
            (n₂ := fun s => if s = Fin.castAdd 1 o ∨ s = Fin.last d then 2 else 1)
            (fun _ => (1 : K))
            (fun idx => if (idx (Fin.castAdd 1 o)).1 = (idx (Fin.last d)).1 then 1 else 0)
        -- (1) Pinning inequality on `d + 2` sites
        (∀ (q : ∀ (n : Fin (d + 2) → ℕ), ((∀ s : Fin (d + 2), Fin (n s)) → K) → ℝ),
          IsValPrice q → ExtendsVal p q →
          ∀ (o : Fin d) (n_U : Fin (d + 1) → ℕ) (U : (∀ s : Fin (d + 1), Fin (n_U s)) → K),
            (∃ idx, U idx ≠ 0) →
            let n_V : Fin (d + 1) → ℕ := fun s => n_U s * eoyDims o s
            let V : (∀ s : Fin (d + 1), Fin (n_V s)) → K := kronCoord U (eoyCoord o)
            let edge01Dims : Fin (d + 2) → ℕ :=
              fun s => if s = Fin.natAdd d (0 : Fin 2) ∨ s = Fin.natAdd d (1 : Fin 2) then 2 else 1
            let edge01Coord : (∀ s : Fin (d + 2), Fin (edge01Dims s)) → K :=
              fun idx => if (idx (Fin.natAdd d (0 : Fin 2))).1 = (idx (Fin.natAdd d (1 : Fin 2))).1 then 1 else 0
            betaVal p n_V V ≤
              (1 / 2) * q (padSiteDims (r := 2) 0 n_V) (padSiteEntry (r := 2) 0 V) +
              (1 / 2) * q (padSiteDims (r := 2) 1 n_V) (padSiteEntry (r := 2) 1 V) -
              cD * (q edge01Dims edge01Coord / Real.log 2) ^ 2) ∧
        -- (2) Simultaneous minimizer on `d + r` sites
        (∀ (r : ℕ) (n_V : Fin r → Fin (d + 1) → ℕ)
            (V_fam : ∀ k : Fin r, (∀ s : Fin (d + 1), Fin (n_V k s)) → K),
          (∀ k, ∃ idx, V_fam k idx ≠ 0) →
          ∃ q : ∀ (n : Fin (d + r) → ℕ), ((∀ s : Fin (d + r), Fin (n s)) → K) → ℝ,
            IsValPrice q ∧ ExtendsVal p q ∧
            ∀ k : Fin r, q (padSiteDims k (n_V k)) (padSiteEntry k (V_fam k)) = betaVal p (n_V k) (V_fam k)) ∧
        -- (3) `C_T / n` estimate for a simultaneous minimizer
        (∀ (r : ℕ) (o : Fin d) (n_U : Fin (d + 1) → ℕ)
            (U_fam : Fin r → ((∀ s : Fin (d + 1), Fin (n_U s)) → K)),
          (∀ k, ∃ idx, U_fam k idx ≠ 0) →
          let n_V : Fin (d + 1) → ℕ := fun s => n_U s * eoyDims o s
          let V_fam : Fin r → ((∀ s : Fin (d + 1), Fin (n_V s)) → K) := fun k => kronCoord (U_fam k) (eoyCoord o)
          let decodePow {m : ℕ} : ∀ t : ℕ, Fin (m ^ t) → Fin t → Fin m :=
            Nat.rec (motive := fun t => Fin (m ^ t) → Fin t → Fin m)
              (fun _ i => Fin.elim0 i)
              (fun _ ih idx => Fin.snoc (ih (finProdFinEquiv.symm idx).1) (finProdFinEquiv.symm idx).2)
          let starDims : Fin (d + r) → ℕ :=
            Fin.addCases (fun i => n_V (Fin.castAdd 1 i) ^ r) (fun _ => n_V (Fin.last d))
          let starEnt : (∀ s : Fin (d + r), Fin (starDims s)) → K :=
            fun idx =>
              ∏ k : Fin r,
                V_fam k (Fin.lastCases (motive := fun s => Fin (n_V s))
                  (Fin.cast (Fin.addCases_right k) (idx (Fin.natAdd d k)))
                  (fun i => decodePow r (Fin.cast (Fin.addCases_left i) (idx (Fin.castAdd r i))) k))
          ∀ (q : ∀ (n : Fin (d + r) → ℕ), ((∀ s : Fin (d + r), Fin (n s)) → K) → ℝ),
            IsValPrice q → ExtendsVal p q →
            (∀ k : Fin r, q (padSiteDims k n_V) (padSiteEntry k (V_fam k)) = betaVal p n_V (V_fam k)) →
            ∀ (n_T : Fin (d + r) → ℕ) (T : (∀ s : Fin (d + r), Fin (n_T s)) → K),
              (∃ idx, T idx ≠ 0) →
              ∀ (n : ℕ), 0 < n →
                let C_T : ℝ := (∑ k : Fin r, (Real.log (n_T (Fin.natAdd d k) : ℝ)) ^ 2) / (8 * cD)
                let WT_dims : Fin (d + r) → ℕ := fun s => starDims s ^ n * n_T s
                let WT_ent : (∀ s : Fin (d + r), Fin (WT_dims s)) → K :=
                  kronCoord (kronPowCoord starEnt n) T
                q n_T T - C_T / (n : ℝ) ≤
                  betaVal p WT_dims WT_ent - (n : ℝ) * ∑ k : Fin r, betaVal p n_V (V_fam k) ∧
                betaVal p WT_dims WT_ent - (n : ℝ) * ∑ k : Fin r, betaVal p n_V (V_fam k) ≤
                  q n_T T) ∧
        -- (4) Compatibility of simultaneous minimizers on `F`-tensors along `f : Fin r → Fin r'`
        (∀ {r r' : ℕ} (hr : 1 < r) (f : Fin r → Fin r') (o : Fin d)
            (n_U : Fin (d + 1) → ℕ) (U_fam : Fin r' → ((∀ s : Fin (d + 1), Fin (n_U s)) → K)),
          (∀ j, ∃ idx, U_fam j idx ≠ 0) →
          let n_V : Fin (d + 1) → ℕ := fun s => n_U s * eoyDims o s
          let V_fam : Fin r' → ((∀ s : Fin (d + 1), Fin (n_V s)) → K) := fun j => kronCoord (U_fam j) (eoyCoord o)
          ∀ (q : ∀ (n : Fin (d + r) → ℕ), ((∀ s : Fin (d + r), Fin (n s)) → K) → ℝ)
            (q' : ∀ (n : Fin (d + r') → ℕ), ((∀ s : Fin (d + r'), Fin (n s)) → K) → ℝ),
            IsValPrice q → ExtendsVal p q →
            (∀ k : Fin r, q (padSiteDims k n_V) (padSiteEntry k (V_fam (f k))) = betaVal p n_V (V_fam (f k))) →
            IsValPrice q' → ExtendsVal p q' →
            (∀ j : Fin r', q' (padSiteDims j n_V) (padSiteEntry j (V_fam j)) = betaVal p n_V (V_fam j)) →
            ∀ (Q_F : Price F (d + r) (by omega)) (Q'_F : Price F (d + r') (by omega)),
              (∀ (n : Fin (d + r) → ℕ) (c : (∀ s, Fin (n s)) → F), (∃ idx, c idx ≠ 0) →
                Q_F.eval (coordTensor F n c) = q n (fun idx => ι (c idx))) →
              (∀ (n : Fin (d + r') → ℕ) (c : (∀ s, Fin (n s)) → F), (∃ idx, c idx ≠ 0) →
                Q'_F.eval (coordTensor F n c) = q' n (fun idx => ι (c idx))) →
              ∀ (T : MME.TensorObj F r), T.t ≠ 0 →
                Q_F.eval (relabelObj F (Fin.natAdd d) T) =
                  Q'_F.eval (relabelObj F (Fin.natAdd d ∘ f) T)) := by
  sorry

end SimpleOmega94
