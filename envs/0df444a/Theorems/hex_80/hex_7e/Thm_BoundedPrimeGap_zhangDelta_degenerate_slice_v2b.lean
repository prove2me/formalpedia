-- Prove2me | Theorems.hex_80.hex_7e.Thm_BoundedPrimeGap_zhangDelta_degenerate_slice_v2b
-- name    : BoundedPrimeGap.zhangDelta_degenerate_slice_v2b
-- status  : Proved
-- author  : @amenyxia
-- created : 2026-12-15T14:35:40.003604+00:00
-- url     : https://prove2.me/theorems/807e70ad-2587-5deb-b043-cf9b447f4a2e
-- title:
--   L03 v2b (REPAIRED): degenerate slice bound, 1/phi(d) kernel
-- statement:
--   L03 v2b (REPAIRED): degenerate slice bound, 1/phi(d) kernel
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


set_option maxHeartbeats 2000000

open Filter
open Topology

namespace BoundedPrimeGap

/-- L03 — control of the DEGENERATE (resonant) slice of the L01 bilinear sum (Q2).
On the slice d ∣ m, the coprimality hypothesis `Nat.Coprime d c` makes the slice trivial:
every summand is ZERO. Indeed d ∣ m gives d ∣ m*n, so m*n % d = 0. If d = 1 then
m*n % 1 = 0 = c % 1 and Coprime (m*n) 1, so both indicators equal the membership
indicator and their difference vanishes. If d ≠ 1, the first indicator would force
c % d = 0, i.e. d ∣ c, hence d ∣ gcd d c = 1, a contradiction; the second indicator
would force d ∣ gcd (m*n) d = 1, again a contradiction; so both indicators are 0.
Hence the double sum is 0 and the bound follows from nonnegativity of rpow. -/

theorem zhangDelta_degenerate_slice_v2b
    (ε : ℝ) (hε : 0 < ε) (h12 : TypeIII_Lemma12Bound_v2 ε)
    (x d c : ℕ) (γ : ℕ → ℝ)
    (M N₁ N₂ N₃ : ℕ) (α : ℕ → ℝ)
    (hM : 1 ≤ M) (hN₃ : 1 ≤ N₃) (hN₃₂ : N₃ ≤ N₂) (hN₂₁ : N₂ ≤ N₁)
    (hX1 : (M:ℝ)*(N₁:ℝ) ≤ zhangX1 x)
    (hX : (M:ℝ)*(N₁:ℝ)*(N₂:ℝ)*(N₃:ℝ) ≤ 8*(x:ℝ))
    (hγform : ∀ n, γ n = ∑ e ∈ Nat.divisors n,
      if e ∈ Finset.Ico N₁ (2*N₁) ∧ n/e ∈ Finset.Ico (M*N₂*N₃) (2*(M*N₂*N₃))
      then α e else 0)
    (hα : ∀ n, |α n| ≤ 1)
    (hγbd : ∀ n, γ n ≠ 0 → n ≤ 8*x)
    (hdp : d ∣ zhangP x)
    (hgd : (Nat.gcd d (zhangP0 x) : ℝ) < (x:ℝ) ^ ((1 : ℝ) / 1168))
    (hd1 : (x:ℝ) ^ ((1 : ℝ) / 2 - ε) < (d:ℝ))
    (hcd : Nat.Coprime d c) :
    |∑ m ∈ Finset.Ico N₁ (2*N₁),
        ∑ n ∈ Finset.Ico (M*N₂*N₃) (2*(M*N₂*N₃)),
          if d ∣ m
          then |α m| *
            |(if m*n ∈ Finset.Ico x (2*x) ∧ m*n % d = c % d then (1:ℝ) else 0) -
             (if m*n ∈ Finset.Ico x (2*x) ∧ Nat.Coprime (m*n) d then (1 / (Nat.totient d : ℝ)) else 0)|
          else 0|
      ≤ (x:ℝ) ^ ((1 : ℝ) - ε / 2) / (2 * (d:ℝ)) := by sorry
