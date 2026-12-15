-- Prove2me | Theorems.hex_92.hex_1f.Thm_BoundedPrimeGap_zhangDelta_core_pointwise_v2
-- name    : BoundedPrimeGap.zhangDelta_core_pointwise_v2
-- status  : Open
-- author  : @amenyxia
-- created : 2026-12-15T14:34:45.967466+00:00
-- url     : https://prove2.me/theorems/921f1446-a6be-54fa-9e53-10d68e768d6e
-- title:
--   L04: pointwise CoreBound_v2 conclusion from L01/L02/L03
-- statement:
--   L04: pointwise CoreBound_v2 conclusion from L01/L02/L03
-- source:
--   orchestrator inline-publish

import Mathlib

-- inlined local definitions (platform Def modules are empty shells)
/-- I(F) = ∫ F^2 over R^k. -/
noncomputable def integralI {k : ℕ} (F : (Fin k → ℝ) → ℝ) : ℝ :=
  ∫ t : Fin k → ℝ, (F t) ^ 2

/-- The dilated simplex c·R_k. -/
def simplex (c : ℝ) (k : ℕ) : Set (Fin k → ℝ) :=
  {t | (∀ i, 0 ≤ t i) ∧ ∑ i, t i ≤ c}

/-- Paper (2.10): D0 = exp(L1/k0), here L1 = log log x and k0 = 3500000. -/
noncomputable def zhangD0 (x : ℕ) : ℝ :=
  Real.exp (Real.log (Real.log (x : ℝ)) / (3500000 : ℝ))

/-- Paper (2.10): P0 = product of primes p <= D0. -/
noncomputable def zhangP0 (x : ℕ) : ℕ :=
  ∏ p ∈ (Finset.range x).filter (fun p : ℕ => p.Prime ∧ (p : ℝ) ≤ zhangD0 x), p

/-- Zhang §3 Lemma 12: T(k;m1,m2;q), written as a sum over ZMod q.  The
    restriction is (l(l+k),q)=1; for squarefree q this is units. -/
noncomputable def zhangT12 (q k m1 m2 : ℕ) [NeZero q] : ℂ :=
  ∑ l : ZMod q,
    if IsUnit l ∧ IsUnit (l + (k : ZMod q)) then
      ∑ t1 : ZMod q, ∑ t2 : ZMod q,
        ZMod.stdAddChar
          ((l : ZMod q) * (t1 : ZMod q)⁻¹ -
            ((l + (k : ZMod q)) : ZMod q) * (t2 : ZMod q)⁻¹ +
            (m1 : ZMod q) * (t1 : ZMod q)⁻¹ -
              (m2 : ZMod q) * (t2 : ZMod q)⁻¹)
    else 0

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

/-- v2 Lemma 12 bound with the explicit implied constant C_epsilon.
    Zhang's estimate is ||T|| <<_eps (k,q)^{1/2} q^{3/2+eps}; the old
    constant-one version was false already at q=3. -/
def TypeIII_Lemma12Bound_v2 (ε : ℝ) : Prop :=
  ∃ C : ℝ, 0 < C ∧
    ∀ (q : ℕ) [NeZero q], Squarefree q → ∀ k m₁ m₂ : ℕ,
      ‖zhangT12 q k m₁ m₂‖ ≤
        C * (Nat.gcd k q : ℝ) ^ ((1 : ℝ) / 2) * (q : ℝ) ^ ((3 : ℝ) / 2 + ε)

/-- J_{i,1-ε}(F): integrate F in coordinate i, square, integrate over
    the (1-ε)-dilated simplex in the remaining coordinates. -/
noncomputable def integralJ {k : ℕ} (ε : ℝ) (i : Fin k) (F : (Fin k → ℝ) → ℝ) : ℝ :=
  ∫ t : Fin k → ℝ,
    if (∀ j : Fin k, j ≠ i → 0 ≤ t j) ∧ (∑ j ∈ Finset.univ.erase i, t j) ≤ 1 - ε then
      (∫ s : ℝ, F (Function.update t i s)) ^ 2 else 0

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


set_option maxHeartbeats 2000000

open Filter
open Topology

namespace BoundedPrimeGap

/-- Zhang's `zhangP x` is a product of DISTINCT primes (a filtered Finset of primes),
hence squarefree. This is the squarefree-modulus fact needed to apply h12 / L02 at
modulus q = d in the complement-slice completion (plan.md Q1). -/
private theorem zhangP_squarefree (x : ℕ) : Squarefree (zhangP x) := by
  unfold zhangP
  refine Finset.squarefree_prod_of_pairwise_isCoprime (fun p hp q hq hpq => ?_)
    (fun p hp => (Finset.mem_filter.mp hp).2.1.squarefree)
  simp only [← Nat.coprime_iff_isRelPrime]
  exact (Nat.coprime_primes (Finset.mem_filter.mp hp).2.1 (Finset.mem_filter.mp hq).2.1).mpr hpq

/-- L04 — the exact pointwise CoreBound_v2 conclusion.
From L01 (bilinear expansion) the sum splits into the nondegenerate slices, bounded via
L02 (general-q T12 bound from h12; the (q/rad q)^{1/2} multiplicity factor is x^{o(1)} on
the CoreBound_v2 ranges) at ≤ x^{1−ε/2}/(2d) each, plus the resonant slice d ∣ m bounded
by L03 at ≤ x^{1−ε/2}/(2d) using gcd(d, zhangP0 x) < x^{1/1168} (the bad-correlation
guard) and d > x^{1/2−ε}. The ε/2 in the target exponent is the Δ-method bookkeeping of
Q3: h12's ε is spent once across the two completion applications (Cauchy–Schwarz splits
the square root over the Fourier-frequency dyadic split), and the window exponents
x^{1/2+2/1168}, x^{1/1168} and all polylog factors are absorbed into x^{ε/2} eventually. -/

theorem zhangDelta_core_pointwise_v2
    (ε : ℝ) (hε : 0 < ε) (h12 : TypeIII_Lemma12Bound_v2 ε)
    (x : ℕ) (γ : ℕ → ℝ) (d c : ℕ)
    (hγ : IsTypeIII_Scale_v2 x γ)
    (hcd : Nat.Coprime d c)
    (hd1 : (x : ℝ) ^ ((1 : ℝ) / 2 - ε) < (d : ℝ))
    (hd2 : (d : ℝ) < (x : ℝ) ^ ((1 : ℝ) / 2 + 2 * ((1 : ℝ) / 1168)))
    (hdp : d ∣ zhangP x)
    (hgd : (Nat.gcd d (zhangP0 x) : ℝ) < (x : ℝ) ^ ((1 : ℝ) / 1168)) :
    |zhangDelta x d c γ| ≤ (x : ℝ) ^ ((1 : ℝ) - ε / 2) / (d : ℝ) := by sorry
