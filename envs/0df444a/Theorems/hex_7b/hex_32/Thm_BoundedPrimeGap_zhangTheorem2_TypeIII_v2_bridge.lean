-- Prove2me | Theorems.hex_7b.hex_32.Thm_BoundedPrimeGap_zhangTheorem2_TypeIII_v2_bridge
-- name    : BoundedPrimeGap.zhangTheorem2_TypeIII_v2_bridge
-- status  : Open
-- author  : @amenyxia
-- created : 2026-12-15T14:37:55.704432+00:00
-- url     : https://prove2.me/theorems/7b325516-b4c5-58b1-9fcd-3af079d0fed0
-- title:
--   3e77 L04: bridge to target
-- statement:
--   3e77 L04: bridge to target
-- source:
--   orchestrator inline-publish

import Mathlib

-- inlined local definitions (platform Def modules are empty shells)
/-- The diameter h_{k-1} - h_0 of a tuple of offsets. -/
noncomputable def diameter {k : ℕ} (h : Fin k → ℕ) : ℕ :=
  sSup (Set.range h) - sInf (Set.range h)

/-- I(F) = ∫ F^2 over R^k. -/
noncomputable def integralI {k : ℕ} (F : (Fin k → ℝ) → ℝ) : ℝ :=
  ∫ t : Fin k → ℝ, (F t) ^ 2

/-- The dilated simplex c·R_k. -/
def simplex (c : ℝ) (k : ℕ) : Set (Fin k → ℝ) :=
  {t | (∀ i, 0 ≤ t i) ∧ ∑ i, t i ≤ c}

/-- Paper §2, after (2.2): C_i(d) = { c : 1 <= c <= d, (c,d)=1,
    P(c-h_i) == 0 (mod d) }.  The last condition is written as the integer
    divisibility d | prod_j (c + h_j - h_i), which is P(c-h_i).  Taking
    c in range d already encodes 1 <= c <= d up to the representative c=d,
    which is coprime to d only when d=1 (a harmless boundary case). -/
def zhangCi (d : ℕ) {k : ℕ} (h : Fin k → ℕ) (i : Fin k) : Finset ℕ :=
  (Finset.range d).filter (fun c =>
    c.Coprime d ∧ ((d : ℤ) ∣ ∏ j : Fin k, ((c : ℤ) + (h j : ℤ) - (h i : ℤ))))

/-- Paper §2: varpi = 1/1168, the exponent in D = x^{1/4+varpi}. -/
noncomputable def zhangVarpi : ℝ := (1 : ℝ) / 1168

/-- Paper (2.13): x_1 = x^{3/8+8ϖ}, with ϖ = 1/1168. -/
noncomputable def zhangX1 (x : ℕ) : ℝ :=
  (x : ℝ) ^ ((3 : ℝ) / 8 + 8 * ((1 : ℝ) / 1168))

/-- The discrepancy of von Mangoldt's function on [x,2x) in the residue class a mod q. -/
noncomputable def Δ (x q a : ℕ) : ℝ :=
  (∑ n ∈ Finset.Ico x (2*x), if n % q = a % q then ArithmeticFunction.vonMangoldt n else 0)
    - (1 / (Nat.totient q : ℝ)) *
      (∑ n ∈ Finset.Ico x (2*x), if n.Coprime q then ArithmeticFunction.vonMangoldt n else 0)

/-- An admissible k-tuple: k strictly increasing offsets whose residues never cover
    all residue classes modulo any prime. Natural-number offsets lose no generality:
    an integer tuple can be translated to this form without changing its diameter. -/
def IsAdmissible {k : ℕ} (h : Fin k → ℕ) : Prop :=
  StrictMono h ∧ ∀ p : ℕ, p.Prime → ¬ Function.Surjective (fun i : Fin k => (h i : ZMod p))

/-- J_{i,1-ε}(F): integrate F in coordinate i, square, integrate over
    the (1-ε)-dilated simplex in the remaining coordinates. -/
noncomputable def integralJ {k : ℕ} (ε : ℝ) (i : Fin k) (F : (Fin k → ℝ) → ℝ) : ℝ :=
  ∫ t : Fin k → ℝ,
    if (∀ j : Fin k, j ≠ i → 0 ≤ t j) ∧ (∑ j ∈ Finset.univ.erase i, t j) ≤ 1 - ε then
      (∫ s : ℝ, F (Function.update t i s)) ^ 2 else 0

/-- Paper (2.5): D = x^{1/4+varpi}. -/
noncomputable def zhangD (x : ℕ) : ℝ :=
  (x : ℝ) ^ ((1 : ℝ) / 4 + zhangVarpi)

/-- Zhang (2.4): Δ(γ; d, c) = Σ_{n∼x, n≡c (d)} γ(n) − (1/φ(d)) Σ_{n∼x,(n,d)=1} γ(n). -/
noncomputable def zhangDelta (x d c : ℕ) (γ : ℕ → ℝ) : ℝ :=
  (∑ n ∈ Finset.Ico x (2 * x), if n % d = c % d then γ n else 0) -
    (1 / (Nat.totient d : ℝ)) *
      (∑ n ∈ Finset.Ico x (2 * x), if n.Coprime d then γ n else 0)

/-- Paper (2.9): P = product of the primes p < D_1 = x^{varpi}. -/
noncomputable def zhangP (x : ℕ) : ℕ :=
  ∏ p ∈ (Finset.range x).filter
      (fun p : ℕ => p.Prime ∧ (p : ℝ) < (x : ℝ) ^ zhangVarpi), p

/-- M_{k,ε}: the supremum of Σ_i J_{i,1-ε}(F) / I(F) over nonzero
    square-integrable F supported on (1+ε)·R_k. -/
noncomputable def M (k : ℕ) (ε : ℝ) : ℝ :=
  sSup {r : ℝ | ∃ F : (Fin k → ℝ) → ℝ,
    (∀ t, t ∉ simplex (1 + ε) k → F t = 0) ∧ integralI F ≠ 0 ∧
    r = (∑ i : Fin k, integralJ ε i F) / integralI F}

/-- Zhang (2.7) / (6.2): the deviation sum over d | P(x), d < D_2, c ∈ C_i(d).
    With γ = θ this is the error bounded by Theorem 2. -/
noncomputable def zhangDeltaSum {k : ℕ} (x : ℕ) (h : Fin k → ℕ) (γ : ℕ → ℝ) : ℝ :=
  ∑ i : Fin k,
    ∑ d ∈ (Nat.divisors (zhangP x)).filter
        (fun d : ℕ => (d : ℝ) < (zhangD x) ^ (2 : ℕ)),
      ∑ c ∈ zhangCi d h i, |zhangDelta x d c γ|

/-- v2 Type III scale: gamma is a bounded convolution with the paper's
    scale inequalities M*N1 <= x_1 and N3 <= N2 <= N1, with support in [1,8x].
    The companion weight is bounded by one, so a point mass of arbitrary
    height cannot satisfy the predicate. -/
def IsTypeIII_Scale_v2 (x : ℕ) (γ : ℕ → ℝ) : Prop :=
  ∃ M N₁ N₂ N₃ : ℕ, ∃ α : ℕ → ℝ,
    1 ≤ M ∧ 1 ≤ N₃ ∧ N₃ ≤ N₂ ∧ N₂ ≤ N₁ ∧
    (M : ℝ) * (N₁ : ℝ) ≤ zhangX1 x ∧
    (M : ℝ) * (N₁ : ℝ) * (N₂ : ℝ) * (N₃ : ℝ) ≤ 8 * (x : ℝ) ∧
    (∀ n, γ n = ∑ d ∈ Nat.divisors n,
      if d ∈ Finset.Ico N₁ (2 * N₁) ∧
         n / d ∈ Finset.Ico (M * N₂ * N₃) (2 * (M * N₂ * N₃))
      then α d else 0) ∧
    (∀ n, |α n| ≤ 1) ∧
    (∀ n, γ n ≠ 0 → n ≤ 8 * x)

open Filter
open Topology

namespace BoundedPrimeGap

/-- Exact target shape: the bound for an arbitrary family `γs` of v2-TypeIII weights.
Strategy: filter `zhangDeltaSum_le_of_scale_v2` (L03) through `List.map`/`List.sum`.
CAVEAT (see plan.md, Seed 1): the List-sum step turns a per-γ bound into
`γs.length · (x/3/(log x)^A)`, so as stated the target additionally needs either a
length bound on `γs` or a disjointness/orthogonality property of the family; flagged
for the parent rather than fixed inside the stubs. -/

theorem zhangTheorem2_TypeIII_v2_bridge
    (h : Fin 3500000 → ℕ) (hh : IsAdmissible h) (A : ℝ) :
    ∀ᶠ x : ℕ in atTop,
      ∀ γs : List (ℕ → ℝ),
        (∀ γ ∈ γs, IsTypeIII_Scale_v2 x γ) →
        (γs.map (fun γ => zhangDeltaSum x h γ)).sum ≤
          (x : ℝ) / 3 / (Real.log x) ^ A := by sorry
