-- Prove2me | Theorems.hex_98.hex_9c.Thm_BoundedPrimeGap_zhang_large_moduli_witness_domination
-- name    : BoundedPrimeGap.zhang_large_moduli_witness_domination
-- status  : Open
-- author  : @amenyxia
-- created : 2026-12-15T14:37:54.185662+00:00
-- url     : https://prove2.me/theorems/989cd2c7-5eef-546e-9d5e-3b6d6452e63f
-- title:
--   c9 L03: large-moduli witness domination
-- statement:
--   c9 L03: large-moduli witness domination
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

/-- Paper §2: theta(n) = log n if n is prime, 0 otherwise. -/
noncomputable def zhangTheta (n : ℕ) : ℝ :=
  if n.Prime then Real.log (n : ℝ) else 0

/-- Paper §2: varpi = 1/1168, the exponent in D = x^{1/4+varpi}. -/
noncomputable def zhangVarpi : ℝ := (1 : ℝ) / 1168

/-- Paper (2.13): x_1 = x^{3/8+8ϖ}, with ϖ = 1/1168. -/
noncomputable def zhangX1 (x : ℕ) : ℝ :=
  (x : ℝ) ^ ((3 : ℝ) / 8 + 8 * ((1 : ℝ) / 1168))

/-- Paper (2.13): x_2 = x^{1/2−4ϖ}, with ϖ = 1/1168. -/
noncomputable def zhangX2 (x : ℕ) : ℝ :=
  (x : ℝ) ^ ((1 : ℝ) / 2 - 4 * ((1 : ℝ) / 1168))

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

/-- Paper §2: Delta(gamma; d,c) = sum_{n~x, n=c(d)} gamma(n)
    - (1/phi(d)) sum_{n~x, (n,d)=1} gamma(n). -/
noncomputable def zhangDisc (x d c : ℕ) : ℝ :=
  (∑ n ∈ Finset.Ico x (2 * x), if n % d = c % d then zhangTheta n else 0) -
    (1 / (Nat.totient d : ℝ)) *
      (∑ n ∈ Finset.Ico x (2 * x), if n.Coprime d then zhangTheta n else 0)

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

/-- Paper (2.7), with the Lambda-to-theta replacement of §6.  This is the
    error which Theorem 2 of the paper bounds. -/
noncomputable def zhangError (x : ℕ) {k : ℕ} (h : Fin k → ℕ) : ℝ :=
  ∑ i : Fin k,
    ∑ d ∈ (Nat.divisors (zhangP x)).filter (fun d : ℕ => (d : ℝ) < (zhangD x) ^ 2),
      ∑ c ∈ zhangCi d h i, |zhangDisc x d c|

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

/-- v2 Type I/II scale: gamma is a bounded two-factor convolution whose
    convolution scale N is tied to x, whose product support stays in [1,4x].
    This rules out the unconstrained point-mass counterexample. -/
def IsTypeI_II_Scale_v2 (x : ℕ) (γ : ℕ → ℝ) : Prop :=
  ∃ N M : ℕ, ∃ α β : ℕ → ℝ,
    1 ≤ N ∧ 1 ≤ M ∧
    ((zhangX1 x < (N : ℝ) ∧ (N : ℝ) ≤ zhangX2 x) ∨
      (zhangX2 x < (N : ℝ) ∧ (N : ℝ) < 2 * (x : ℝ) ^ ((1 : ℝ) / 2))) ∧
    (M : ℝ) * (N : ℝ) ≤ 4 * (x : ℝ) ∧
    (∀ n, γ n = ∑ d ∈ Nat.divisors n,
      if d ∈ Finset.Ico N (2 * N) ∧ n / d ∈ Finset.Ico M (2 * M)
      then α d * β (n / d) else 0) ∧
    (∀ n, |α n| ≤ 1) ∧ (∀ n, |β n| ≤ 1) ∧
    (∀ n, γ n ≠ 0 → n ≤ 4 * x)

open Filter
open Topology

namespace BoundedPrimeGap

/-- L03 (large moduli: witnesses + domination).  For all sufficiently large x
    there exist lists `γ12s γ3s : List (ℕ → ℝ)` of the §6 discrepancy weights
    such that

    (i)  every `γ ∈ γ12s` satisfies `IsTypeI_II_Scale_v2 x γ` and every
         `γ ∈ γ3s` satisfies `IsTypeIII_Scale_v2 x γ` (bounded two- or three-factor
         convolutions with x-tied scales, support in `[1,4x]` resp. `[1,8x]`);

    (ii) the large-modulus part of `zhangError` (moduli `X1 ≤ d < (zhangD x)^2`) is
         dominated by the summed Δ:
         `∑_i ∑_{X1≤d<(zhangD x)^2} ∑_{c∈Ci} |zhangDisc x d c|
            ≤ ∑_{γ∈γ12s} zhangDeltaSum x h γ + ∑_{γ∈γ3s} zhangDeltaSum x h γ`.

    CONSTRUCTED witnesses (see plan.md): with `N₁₂ = ⌈X1⌉+1`, `M₁₂ = x / N₁₂`,
    bounded Vaughan coefficients `α₁₂,β₁₂` (|·|≤1),
    `γ₁₂ n = ∑_{d∣n} [d∈Ico N₁₂ (2N₁₂) ∧ n/d∈Ico M₁₂ (2M₁₂)] · α₁₂ d·β₁₂ (n/d)`,
    and `γ12s := [γ₁₂]`; dually `γ₃` from `N₁=⌊X1⌋, M₃=1, N₂=N₃=⌊x^{1/3.1}⌋`
    with bounded `α₃`, and `γ3s := [γ₃]`.  Each satisfies its v2 scale predicate
    BY CONSTRUCTION (the convolution formula is definitional).  (ii) is the §6
    discrepancy comparison: termwise `|zhangDisc x d c| ≤ Σ_γ |zhangDelta x d c γ|`
    over the chosen families, invoked via BV / Lemma 8 truncation / Lemma 12. -/

theorem zhang_large_moduli_witness_domination (h : Fin 3500000 → ℕ) (hh : IsAdmissible h) :
    ∀ᶠ x : ℕ in atTop,
      ∃ γ12s γ3s : List (ℕ → ℝ),
        (∀ γ ∈ γ12s, IsTypeI_II_Scale_v2 x γ) ∧
        (∀ γ ∈ γ3s, IsTypeIII_Scale_v2 x γ) ∧
        (∑ i : Fin 3500000,
            ∑ d ∈ (Nat.divisors (zhangP x)).filter
                (fun d : ℕ => zhangX1 x ≤ (d : ℝ) ∧ (d : ℝ) < (zhangD x) ^ 2),
              ∑ c ∈ zhangCi d h i, |zhangDisc x d c|) ≤
          (γ12s.map (fun γ => zhangDeltaSum x h γ)).sum +
            (γ3s.map (fun γ => zhangDeltaSum x h γ)).sum := by sorry
