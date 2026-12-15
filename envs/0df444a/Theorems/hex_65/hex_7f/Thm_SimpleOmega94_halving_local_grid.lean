-- Prove2me | Theorems.hex_65.hex_7f.Thm_SimpleOmega94_halving_local_grid
-- name    : SimpleOmega94.halving_local_grid
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-15T05:16:00.251713+00:00
-- url     : https://prove2.me/theorems/657f0eaa-07bd-56e7-85ac-7e63e9d25c90
-- title:
--   Local-Grid Algorithmic Primitives for Proposition 7.4: Hypercube Averaging, Prefix Sums, Subtree-OR, and Fixpoint Verification
-- statement:
--   We establish five low-state hypercube and graph-fixpoint algorithmic primitives supporting the local witness-grid verifier `(1e-ii)` of Proposition 7.4 (halving pass):
--
--   1. **$P$-bit ceiling-rounded hypercube average (`approxAvgP`):** Starting from $a_0(x) = f(x) \cdot 2^P$ ($0 \le f(x) \le M$) and iterating $a_{k+1}(x) = \lfloor (a_k(x) + a_k(x \oplus e_k) + 1) / 2 \rfloor$ over the $\mu$ hypercube axes requires only $O(\log(M \cdot 2^P))$ bits of state per node (independent of $\mu$), produces a constant final value $\mathrm{approxAvgP}(P, f)$ across all $x \in \{0,1\}^\mu$, and obeys the tight two-sided bounds
--      $$\Bigl(\sum_{x} f(x)\Bigr) 2^P \;\le\; 2^\mu \,\mathrm{approxAvgP}(P, f) \;\le\; \Bigl(\sum_{x} f(x)\Bigr) 2^P + \frac{\mu}{2}\, 2^\mu.$$
--
--   2. **Midpoint colony bijection (`yMid`):** For every $\varrho \ge 1$, the map $(j, p) \mapsto (2p + 1) 2^{\varrho - 1 - j}$ bijects $\{(j, p) : 0 \le j < \varrho,\; 0 \le p < 2^j\}$ onto $\{1, \dots, 2^\varrho - 1\}$ with inverse $(j_{\mathrm{mid}}, p_{\mathrm{mid}})$ computable from the trailing-zero count, and places each colony owner inside its own dyadic interval: $\mathrm{yMid}(\varrho, j, p) \gg (\varrho - j) = p$.
--
--   3. **XOR-shift hypercube parallel prefix and colony sum (`hypPrefIter`):** For any linear automorphism $\alpha$ of $\mathbb{F}_2^\varrho$ and dyadic colony-depth assignment $\mathrm{colDepth} : \mathrm{Fin}(2^\varrho) \to \{0, \dots, \varrho\}$ constant on colonies, $\varrho$ XOR-shift butterfly layers carrying only two natural-number registers compute simultaneously, for every $i \in \mathrm{Fin}(2^\varrho)$, both the full colony sum $\sum_{i' \in \mathrm{col}(i)} \mathrm{val}(i')$ and the strict prefix sum $\sum_{i' \in \mathrm{col}(i),\; \alpha(i') < \alpha(i)} \mathrm{val}(i')$, with all intermediate values bounded by the colony total.
--
--   4. **Simultaneous hypercube subtree-OR (`upOrIter`):** For any linear automorphism $\theta$ of $\mathbb{F}_2^\mu$ and predicate family $M : \mathrm{Fin}(\varrho+1) \to \mathrm{Fin}(2^\mu) \to \mathrm{Bool}$ constant on level-$j$ dyadic subcubes, $\varrho$ XOR-shift layers carrying $\varrho + 1$ bits compute simultaneously for all $j \in \{0, \dots, \varrho\}$ the existence of a marked level-$(j+s)$ subcube inside the level-$j$ subcube of $x$, together with exact shifted-subinterval invariance under XOR translation.
--
--   5. **Unique-fixpoint local verification:** Both the Bellman–Ford base-exponent recurrence (`baseExpStep` with positive edge weights $\lfloor \mathrm{stepOf}(e) / 2 \rfloor \ge 1$) and any strictly downward-recursive level marking recurrence (`colMark`, `baseMark`) admit unique fixpoints, so a single local graph-neighbor consistency pass suffices to certify the exact iterated output.
--
--   Together, these primitives ensure that every subround and reset step of Proposition 7.4 can be verified by an XOR-shifted local witness grid of state width $O_D(\log(B r \mu))$.

import Definitions.hex_9b.hex_30.Def_SimpleOmega94_Networks
import Mathlib.Data.Real.Basic
import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.Bitwise
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Logic.Equiv.Defs

set_option autoImplicit false

open BigOperators
open scoped Classical

namespace SimpleOmega94

/-- **Local-grid algorithmic primitives for Proposition 7.4 Part (1) `(1e-ii)` & `halving_beat_local`:**
1. **`P`-bit ceiling-rounded hypercube average (`approxAvgP`):** runs in `μ` XOR-shift layers with
   `O(log(M * 2^P))` bits (NO linear `μ` state!), satisfying exact lower bound
   `(∑ x, f x) * 2^P ≤ 2^μ * approxAvgP P f` and tight upper bound
   `2 * 2^μ * approxAvgP P f ≤ 2 * (∑ x, f x) * 2^P + μ * 2^μ`.
2. **Midpoint colony bijection (`yMid` / `jOfYMid` / `pOfYMid`):** bijects `{ (j, p) | j < ϱ, p < 2^j }`
   onto `{ 1, ..., 2^ϱ - 1 }` with `yMid ϱ j p >>> (ϱ - j) = p` (every colony owner sits inside its
   own dyadic interval!).
3. **XOR-shift hypercube parallel prefix & colony sum (`hypPrefIter`):** computes both colony-wide
   sums and `<`-prefix sums in `ϱ` XOR-shift layers using only 2 integers of state.
4. **XOR-shift subtree-OR (`upOrIter`) + shifted-subinterval invariance:** computes `∃ q < 2^s`
   over `M (j + s)` for ALL `j ∈ 0..ϱ` simultaneously in `ϱ` XOR-shift layers using `ϱ + 1` bits.
5. **Unique-fixpoint parallel verification lemmas** for `baseExp` Bellman-Ford (1 graph-neighbor
   pass!), `colMark` (1 graph-neighbor pass!), and `baseMark` (1 graph-neighbor pass!). -/
theorem halving_local_grid :
    -- (1) `P`-bit ceiling-rounded hypercube average
    let approxAvgStep {μ : ℕ} (k : ℕ) (f : (Fin μ → Bool) → ℕ) : (Fin μ → Bool) → ℕ :=
      fun x =>
        if _hk : k < μ then
          let x' : Fin μ → Bool := fun j => if j.1 = k then !x j else x j
          (f x + f x' + 1) / 2
        else f x
    let approxAvgIter {μ : ℕ} (P : ℕ) (f : (Fin μ → Bool) → ℕ) : ℕ → (Fin μ → Bool) → ℕ :=
      Nat.rec (fun x => f x * 2 ^ P) (fun k prev => approxAvgStep k prev)
    let approxAvgP {μ : ℕ} (P : ℕ) (f : (Fin μ → Bool) → ℕ) : ℕ :=
      approxAvgIter P f μ (fun _ => false)
    -- (2) Midpoint colony bijection `yMid`
    let yMid (ϱ j p : ℕ) : ℕ := (2 * p + 1) * 2 ^ (ϱ - 1 - j)
    let ctzUp (ϱ y : ℕ) : ℕ := ((List.range ϱ).find? (fun k => Nat.testBit y k)).getD 0
    let jOfYMid (ϱ y : ℕ) : ℕ := ϱ - 1 - ctzUp ϱ y
    let pOfYMid (ϱ y : ℕ) : ℕ := (y >>> ctzUp ϱ y) / 2
    -- (3) Hypercube parallel prefix & colony sum (`hypPrefIter`)
    let hypPrefStep (ϱ : ℕ) (αPerm αInv : Fin (2 ^ ϱ) → Fin (2 ^ ϱ))
        (colDepth : Fin (2 ^ ϱ) → ℕ) (k : ℕ)
        (st : Fin (2 ^ ϱ) → ℕ × ℕ) (i : Fin (2 ^ ϱ)) : ℕ × ℕ :=
      if hk : k < ϱ then
        if k < ϱ - colDepth i then
          let s : Fin (2 ^ ϱ) := αInv ⟨2 ^ k, Nat.pow_lt_pow_right Nat.one_lt_two hk⟩
          let i' : Fin (2 ^ ϱ) := ⟨i.1 ^^^ s.1, Nat.xor_lt_two_pow i.2 s.2⟩
          let cur := st i
          let sib := st i'
          (cur.1 + sib.1, if Nat.testBit (αPerm i).1 k then cur.2 + sib.1 else cur.2)
        else st i
      else st i
    let hypPrefIter (ϱ : ℕ) (αPerm αInv : Fin (2 ^ ϱ) → Fin (2 ^ ϱ))
        (colDepth : Fin (2 ^ ϱ) → ℕ) (val : Fin (2 ^ ϱ) → ℕ) : ℕ → Fin (2 ^ ϱ) → ℕ × ℕ :=
      Nat.rec (fun i => (val i, 0)) (fun k prev => hypPrefStep ϱ αPerm αInv colDepth k prev)
    -- (4) Hypercube simultaneous subtree-OR (`upOrIter`) for ALL `j ∈ 0..ϱ`
    let upOrInit (μ ϱ s : ℕ) (M : Fin (ϱ + 1) → Fin (2 ^ μ) → Bool)
        (j : Fin (ϱ + 1)) (x : Fin (2 ^ μ)) : Bool :=
      if hjs : j.1 + s ≤ ϱ then M ⟨j.1 + s, Nat.lt_succ_of_le hjs⟩ x else false
    let upOrStep (μ ϱ s : ℕ) (hϱμ : ϱ ≤ μ) (θInv : Fin (2 ^ μ) → Fin (2 ^ μ))
        (k : ℕ) (u : Fin (ϱ + 1) → Fin (2 ^ μ) → Bool)
        (j : Fin (ϱ + 1)) (x : Fin (2 ^ μ)) : Bool :=
      if hk : k < ϱ then
        if ϱ - (j.1 + s) ≤ k ∧ k < ϱ - j.1 then
          let sh : Fin (2 ^ μ) := θInv ⟨2 ^ k, Nat.pow_lt_pow_right Nat.one_lt_two (Nat.lt_of_lt_of_le hk hϱμ)⟩
          let x' : Fin (2 ^ μ) := ⟨x.1 ^^^ sh.1, Nat.xor_lt_two_pow x.2 sh.2⟩
          u j x || u j x'
        else u j x
      else u j x
    let upOrIter (μ ϱ s : ℕ) (hϱμ : ϱ ≤ μ) (θInv : Fin (2 ^ μ) → Fin (2 ^ μ))
        (M : Fin (ϱ + 1) → Fin (2 ^ μ) → Bool) : ℕ → Fin (ϱ + 1) → Fin (2 ^ μ) → Bool :=
      Nat.rec (upOrInit μ ϱ s M) (fun k prev => upOrStep μ ϱ s hϱμ θInv k prev)
    -- (5) Bellman-Ford `baseExpStep`
    let baseExpStep (H E : ℕ) (src dst : Fin E → Fin H) (stepOf : Fin E → ℕ)
        (eCur : Fin H → ℕ) (v : Fin H) : ℕ :=
      let s1 := (Finset.univ.filter fun e : Fin E => src e = v).fold min (eCur v)
        (fun e => eCur (dst e) + stepOf e / 2)
      (Finset.univ.filter fun e : Fin E => dst e = v).fold min s1
        (fun e => eCur (src e) + stepOf e / 2)
    -- Clause (1): `approxAvgP` properties
    (∀ (μ P M : ℕ) (f : (Fin μ → Bool) → ℕ),
      (∀ x, f x ≤ M) →
      (∀ k x, approxAvgIter P f k x ≤ M * 2 ^ P) ∧
      (∀ x, approxAvgIter P f μ x = approxAvgP P f) ∧
      (∑ x : Fin μ → Bool, f x) * 2 ^ P ≤ 2 ^ μ * approxAvgP P f ∧
      2 * (2 ^ μ * approxAvgP P f) ≤ 2 * ((∑ x : Fin μ → Bool, f x) * 2 ^ P) + μ * 2 ^ μ) ∧
    -- Clause (2): `yMid` bijection & containment properties
    (∀ (ϱ : ℕ), 1 ≤ ϱ →
      (∀ j p, j < ϱ → p < 2 ^ j →
        1 ≤ yMid ϱ j p ∧ yMid ϱ j p < 2 ^ ϱ ∧
        yMid ϱ j p >>> (ϱ - j) = p ∧
        jOfYMid ϱ (yMid ϱ j p) = j ∧ pOfYMid ϱ (yMid ϱ j p) = p) ∧
      (∀ y, 1 ≤ y → y < 2 ^ ϱ →
        jOfYMid ϱ y < ϱ ∧ pOfYMid ϱ y < 2 ^ (jOfYMid ϱ y) ∧
        yMid ϱ (jOfYMid ϱ y) (pOfYMid ϱ y) = y)) ∧
    -- Clause (3): `hypPrefIter` exact colony sum & prefix sum
    (∀ (ϱ : ℕ) (αPerm : Equiv.Perm (Fin (2 ^ ϱ)))
      (colDepth : Fin (2 ^ ϱ) → ℕ) (val : Fin (2 ^ ϱ) → ℕ),
      (∀ i₁ i₂ : Fin (2 ^ ϱ),
        (αPerm ⟨i₁.1 ^^^ i₂.1, Nat.xor_lt_two_pow i₁.2 i₂.2⟩).1 = (αPerm i₁).1 ^^^ (αPerm i₂).1) →
      (∀ i, colDepth i ≤ ϱ) →
      (∀ i i', (αPerm i').1 >>> (ϱ - colDepth i) = (αPerm i).1 >>> (ϱ - colDepth i) →
        colDepth i' = colDepth i) →
      ∀ (i : Fin (2 ^ ϱ)),
        (hypPrefIter ϱ (fun x => αPerm x) (fun x => αPerm.symm x) colDepth val ϱ i).1 =
          (∑ i' ∈ Finset.univ.filter (fun i' : Fin (2 ^ ϱ) =>
              (αPerm i').1 >>> (ϱ - colDepth i) = (αPerm i).1 >>> (ϱ - colDepth i)), val i') ∧
        (hypPrefIter ϱ (fun x => αPerm x) (fun x => αPerm.symm x) colDepth val ϱ i).2 =
          (∑ i' ∈ Finset.univ.filter (fun i' : Fin (2 ^ ϱ) =>
              (αPerm i').1 >>> (ϱ - colDepth i) = (αPerm i).1 >>> (ϱ - colDepth i) ∧
              (αPerm i').1 < (αPerm i).1), val i') ∧
        ∀ k, k ≤ ϱ →
          (hypPrefIter ϱ (fun x => αPerm x) (fun x => αPerm.symm x) colDepth val k i).1 ≤
            (∑ i' ∈ Finset.univ.filter (fun i' : Fin (2 ^ ϱ) =>
                (αPerm i').1 >>> (ϱ - colDepth i) = (αPerm i).1 >>> (ϱ - colDepth i)), val i') ∧
          (hypPrefIter ϱ (fun x => αPerm x) (fun x => αPerm.symm x) colDepth val k i).2 ≤
            (∑ i' ∈ Finset.univ.filter (fun i' : Fin (2 ^ ϱ) =>
                (αPerm i').1 >>> (ϱ - colDepth i) = (αPerm i).1 >>> (ϱ - colDepth i)), val i')) ∧
    -- Clause (4): `upOrIter` exact subtree-OR & shifted-subinterval invariance
    ((∀ (f : ℕ → Bool) (p s τs : ℕ),
        (∃ q, q < 2 ^ s ∧ f (((p <<< s) ^^^ q) ^^^ τs) = true) ↔
        (∃ q', q' < 2 ^ s ∧ f (((p ^^^ (τs >>> s)) <<< s) ^^^ q') = true)) ∧
     (∀ (μ ϱ s : ℕ) (hϱμ : ϱ ≤ μ) (θPerm : Equiv.Perm (Fin (2 ^ μ)))
        (M : Fin (ϱ + 1) → Fin (2 ^ μ) → Bool),
        (∀ x y : Fin (2 ^ μ),
          (θPerm ⟨x.1 ^^^ y.1, Nat.xor_lt_two_pow x.2 y.2⟩).1 = (θPerm x).1 ^^^ (θPerm y).1) →
        (∀ (j : Fin (ϱ + 1)) (x y : Fin (2 ^ μ)),
          (θPerm x).1 >>> (ϱ - j.1) = (θPerm y).1 >>> (ϱ - j.1) → M j x = M j y) →
        ∀ (j : Fin (ϱ + 1)) (x : Fin (2 ^ μ)),
          upOrIter μ ϱ s hϱμ (fun z => θPerm.symm z) M ϱ j x = true ↔
            ∃ (hjs : j.1 + s ≤ ϱ) (q : ℕ), q < 2 ^ s ∧
              ∃ x' : Fin (2 ^ μ),
                (θPerm x').1 >>> (ϱ - (j.1 + s)) =
                  (((θPerm x).1 >>> (ϱ - j.1)) <<< s) ^^^ q ∧
                M ⟨j.1 + s, Nat.lt_succ_of_le hjs⟩ x' = true)) ∧
    -- Clause (5): Unique-fixpoint verification for `baseExp`, `colMark`, and `baseMark`
    ((∀ (H E ϱ fExp : ℕ) (src dst : Fin E → Fin H) (stepOf : Fin E → ℕ)
        (eInit f : Fin H → ℕ),
        (∀ e, 1 ≤ stepOf e / 2) →
        (∀ v, fExp ≤ eInit v ∧ eInit v ≤ ϱ) →
        (∀ v, f v =
          (Finset.univ.filter fun e : Fin E => dst e = v).fold min
            ((Finset.univ.filter fun e : Fin E => src e = v).fold min (eInit v)
              (fun e => f (dst e) + stepOf e / 2))
            (fun e => f (src e) + stepOf e / 2)) →
        f = Nat.iterate (baseExpStep H E src dst stepOf) (ϱ + 1) eInit) ∧
     (∀ (α : Type) (ϱ : ℕ) (rhs : (Fin (ϱ + 1) → α → ℕ → Bool) → Fin (ϱ + 1) → α → ℕ → Bool)
        (M₁ M₂ : Fin (ϱ + 1) → α → ℕ → Bool),
        (∀ (A B : Fin (ϱ + 1) → α → ℕ → Bool) (j : Fin (ϱ + 1)) (v : α) (p : ℕ),
          (∀ (j' : Fin (ϱ + 1)), j.1 < j'.1 → ∀ v' p', A j' v' p' = B j' v' p') →
          rhs A j v p = rhs B j v p) →
        (∀ j v p, M₁ j v p = rhs M₁ j v p) →
        (∀ j v p, M₂ j v p = rhs M₂ j v p) →
        M₁ = M₂)) := by
  sorry

end SimpleOmega94
