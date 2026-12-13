-- Prove2me | Theorems.hex_b2.hex_48.Thm_Delayed_delayedViolations
-- name    : Delayed.delayedViolations
-- status  : Proved
-- author  : @JWang226
-- created : 2026-12-13T01:59:25.340976+00:00
-- url     : https://prove2.me/theorems/b248898b-71ed-57ce-9251-cd6f0d1aee01
-- title:
--   Arbitrarily delayed violations of additivity of classical capacity
-- statement:
--   For a finite quantum channel $T$, let $c_k(T)=\chi(T^{\otimes k})/k$ be the optimized Holevo information per use, and let $h_\alpha(T)$ be the minimum output Rényi entropy of order $\alpha$ in bits.
--
--   There are absolute constants $\delta>0$ and $K$ and uniform algorithms with the following property. Given positive integers $N,g,\Delta$, set $n=N+\Delta$. The algorithms compute a qubit count $q\le Kgn^2/\Delta$, integers $R,t_*$ and the exact rational Choi data of two mixed-unitary channels $T,T_0$ on $q$ qubits. Applying either channel twice in succession gives the completely depolarizing channel. The comparison channel satisfies $c_k(T_0)=R$ for every $k\ge1$. For the same $T$, simultaneously for every $0\le\alpha\le1+\delta$,
--   $$
--   \begin{aligned}
--   c_k(T)&=R,& h_\alpha(T^{\otimes k})&=kt_* &&(1\le k\le N),\\
--   c_k(T)&>R+g,& h_\alpha(T^{\otimes k})&<k(t_*-g) &&(k\ge n).
--   \end{aligned}
--   $$
--
--   In particular, $\Delta=1$ gives the first violation at exactly $N+1$ uses.
--
--   **Formalization Note**
--
--   The Lean library indexes a block of $k$ uses by $j=k-1$. The header encodes each signed integer as a difference of naturals. The entry algorithm selects $T$ with false and $T_0$ with true.
-- source:
--   Jinzhao Wang, Arbitrarily delayed violations of additivity of classical capacity, manuscript (12 December 2026), Theorem 1, p. 2, Eq. (1). Lean declaration Delayed.delayedViolations. The constructive part is in Section III.C, pp. 10–11.

import Definitions.hex_12.hex_9e.Def_DelayedChannelData
import Mathlib.Computability.Partrec

set_option autoImplicit false
open Nonadditivity.Channels Nonadditivity.Entropy Nonadditivity.RegularizedHolevo
open scoped NNReal
open Delayed

theorem Delayed.delayedViolations :
    ∃ (δ : ℝ) (K : ℕ)
      (header : ℕ × ℕ × ℕ → ℕ × (ℕ × ℕ) × (ℕ × ℕ))
      (entry : (ℕ × ℕ × ℕ) × Bool × (ℕ × ℕ × ℕ × ℕ) → (ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ)),
      0 < δ ∧ Computable header ∧ Computable entry ∧
      ∀ N g Δ : ℕ, 0 < N → 0 < g → 0 < Δ →
        let s := (N, g, Δ)
        let h := header s
        let q := h.1
        let R : ℤ := (h.2.1.1 : ℤ) - h.2.1.2
        let t : ℤ := (h.2.2.1 : ℤ) - h.2.2.2
        q * Δ ≤ K * g * (N + Δ) ^ 2 ∧
        ∃ (f f₀ : ℕ) (T : KrausChannel (Fin (2 ^ q)) (Fin (2 ^ q)) (Fin f))
          (T₀ : KrausChannel (Fin (2 ^ q)) (Fin (2 ^ q)) (Fin f₀)),
          encodesChoi T (fun ijab => entry (s, false, ijab)) ∧
          encodesChoi T₀ (fun ijab => entry (s, true, ijab)) ∧
          mixedUnitary T ∧ mixedUnitary T₀ ∧
          (∀ ρ, T.output (T.output ρ) = maximallyMixed _) ∧
          (∀ ρ, T₀.output (T₀.output ρ) = maximallyMixed _) ∧
          (∀ j : ℕ, normalizedPowerHolevo T₀ j = (R : ℝ)) ∧
          (∀ j : ℕ, j + 1 ≤ N →
            normalizedPowerHolevo T j = (R : ℝ) ∧
            ∀ α : ℝ≥0, (α : ℝ) ≤ 1 + δ →
              IsLeast (renyiBits α '' (positiveTensorPower T j).outputs)
                (((j + 1 : ℕ) : ℝ) * (t : ℝ))) ∧
          (∀ j : ℕ, N + Δ ≤ j + 1 →
            (R : ℝ) + g < normalizedPowerHolevo T j ∧
            ∀ α : ℝ≥0, (α : ℝ) ≤ 1 + δ →
              ∃ ρ, renyiBits α ((positiveTensorPower T j).output ρ) <
                ((j + 1 : ℕ) : ℝ) * ((t : ℝ) - g)) := by sorry
