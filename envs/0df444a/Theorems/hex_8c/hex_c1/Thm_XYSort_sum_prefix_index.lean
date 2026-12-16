-- Prove2me | Theorems.hex_8c.hex_c1.Thm_XYSort_sum_prefix_index
-- name    : XYSort.sum_prefix_index
-- status  : Proved
-- author  : @orz
-- created : 2026-12-16T00:20:06.480201+00:00
-- url     : https://prove2.me/theorems/8cc143e7-afbf-50d4-80b6-6a93fd5a97f8
-- title:
--   Constant-time prefix and bit queries for $A+B$ on the word RAM
-- statement:
--   Let $A$ and $B$ each consist of $n$ nonnegative integers. Put $w=\lceil\log_2(2n)\rceil$ and $D=120000000nw+5$. Assume every sum is below $2^{D-3}$. Use the two representations of a cell $p=(i,j)$ given by
--   $$
--   v_b(p)=A_i+B_j+b\lfloor 2^D/3\rfloor,\qquad b\in\{0,1\}.
--   $$
--   Write $f_{b,k}(p)=\lfloor v_b(p)/2^{D-k}\rfloor$ for its first $k$ bits.
--
--   There are fixed word RAM programs with the following guarantee for all sufficiently large $n$. From the summands in $w$-bit blocks, preprocessing halts within $Cn^2$ instructions on every random tape, for an absolute constant $C$. With probability at least $1-2/n^8$ the resulting index admits a common modulus $1\le q\le n^{60}$ such that simultaneously for every $b$, every $0\le k\le D$ and all cells $p,p'$,
--   $$
--    f_{b,k}(p)\equiv f_{b,k}(p')\pmod q\quad\Longleftrightarrow\quad f_{b,k}(p)=f_{b,k}(p').
--   $$
--   Each query returns both $f_{b,k}(p)\bmod q$ and $f_{b,k}(p)\bmod 2$ within 160 instructions and leaves the memory unchanged.
--
--   This implements the constant-time prefix tests and bit reads for the two shifted grids used to locate sampled sums. The success event covers adaptive queries as well.
--
--   **Formalization Note** The inputs use increasing block order with a stride of $3n$ words. A query uses the final preprocessing registers with the two indices and the depth supplied in registers 51 through 53. The bit-length constant accommodates the integer model constructed for this mission.
-- source:
--   Or Zamir, Sorting X + Y in O(n² log log n) Time, https://zamir.prof/pub/xysort.pdf, pp. 14–15, Sections 6.1 and 6.2, the bit and prefix data structure. The length constant, instruction counts and bounded prime sampler are implementation choices.

import Definitions.hex_97.hex_87.Def_XYRuntime
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Card
open XYSort

theorem XYSort.sum_prefix_index :
    ∃ (P : Program) (Q : Bool → Program) (C n₀ : ℕ), ∀ n ≥ n₀,
      let w := Nat.clog 2 (2*n)
      let D := 120000000*n*w+5
      let run₀ := fun (R : Program) (r m : ℕ → ℕ) (τ : ℕ → Fin (radix R n)) (t : ℕ) =>
        Nat.rec (motive := fun _ => State) ⟨0,r,m⟩
          (fun i s => step R (fun _ : Fin n => 0) (fun _ => 0) s (τ i)) t
      let r₀ := fun j : ℕ => if j=0 then n else if j=1 ∨ j=42 ∨ j=50 then 1
        else if j=41 then 2000000011000*n^2 else if j=43 then 1+40*n else 0
      ∀ A B : Fin n → ℕ, (∀ i j, A i+B j < 2^(120000000*n*w+2)) →
      ∃ bad : Finset (Fin (500*n) → Fin (radix P n)),
        (bad.card:ℝ) / Fintype.card (Fin (500*n) → Fin (radix P n)) ≤ 2/(n:ℝ)^8 ∧
        ∀ m : ℕ → ℕ, (∀ k < 120000000*n+6, ∀ j < 2*n,
          let x := if h : j<n then A ⟨j,h⟩ else if h' : j-n<n then B ⟨j-n,h'⟩ else 0
          m (1+40*n+k*(3*n)+j) = x / 2^(k*w) % 2^w) →
        ∀ τ : ℕ → Fin (radix P n), ∃ t ≤ C*n^2,
          let s := run₀ P r₀ m τ t
          halted P s = true ∧ ((fun i : Fin (500*n) => τ i.val) ∉ bad →
          ∃ q : ℕ, 0<q ∧ q≤n^60 ∧ ∀ (b : Bool) (k : ℕ), k≤D →
            let f := fun p : Fin n × Fin n =>
              (A p.1 + B p.2 + (if b then 2^D / 3 else 0)) / 2^(D-k)
            (∀ p p', f p % q = f p' % q ↔ f p = f p') ∧
            ∀ (p : Fin n × Fin n) (σ : ℕ → Fin (radix (Q b) n)), ∃ u ≤ 160,
              let r := fun j : ℕ => if j=51 then p.1.val else if j=52 then p.2.val
                else if j=53 then k else s.reg j
              let z := run₀ (Q b) r s.mem σ u
              halted (Q b) z = true ∧ z.mem = s.mem ∧ z.reg 2 = f p % q ∧ z.reg 3 = f p % 2) := by sorry
