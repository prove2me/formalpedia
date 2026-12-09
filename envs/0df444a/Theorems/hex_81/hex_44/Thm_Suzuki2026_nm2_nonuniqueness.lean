-- Prove2me | Theorems.hex_81.hex_44.Thm_Suzuki2026_nm2_nonuniqueness
-- name    : Suzuki2026.nm2_nonuniqueness
-- status  : Open
-- author  : @Meshaal Alenezi
-- created : 2026-12-09T20:03:43.581343+00:00
-- url     : https://prove2.me/theorems/81449057-5f9b-5325-bb10-e51634db5ca3
-- title:
--   Theorem 2: inequivalent optimal $(n,n-2)$ codes with identical readout statistics
-- statement:
--   For every $n\ge4$ there are $k\le2^{n-2}$, an interval $(a,b)$ with $a<b$, and families $\rho_x(t)$, $O_i(t)$ on $\mathbb C^k$, continuous in $t$ on $(a,b)$, such that for every $t\in(a,b)$ the $\rho_x(t)$ are density matrices, the $O_i(t)$ bit observables, $\bar b=\sqrt{1-2/n}$ and $\operatorname{Tr}(\rho_x(t)O_i(t))=\chi_i(x)\sqrt{1-2/n}$ for all $x,i$; and the strategies at distinct $s,t\in(a,b)$ are not equivalent.
-- source:
--   T. Suzuki, Exact Rigidity of Optimal (n,n-1) Quantum Random Access Codes, arXiv:2612.05055v1 (2026), Section 2.5, Theorem 2

import Definitions.hex_bb.hex_21.Def_Suzuki2026_Defs
import Mathlib

namespace Suzuki2026

open Matrix

theorem nm2_nonuniqueness {n : ℕ} (hn : 4 ≤ n) :
    ∃ (k : ℕ) (a b : ℝ) (ρ : ℝ → Bits n → Matrix (Fin k) (Fin k) ℂ)
      (O : ℝ → Fin n → Matrix (Fin k) (Fin k) ℂ),
      k ≤ 2 ^ (n - 2) ∧ a < b ∧
      (∀ x, ContinuousOn (fun t => ρ t x) (Set.Ioo a b)) ∧
      (∀ i, ContinuousOn (fun t => O t i) (Set.Ioo a b)) ∧
      (∀ t ∈ Set.Ioo a b, (∀ x, IsDensity (ρ t x)) ∧ (∀ i, IsBitObservable (O t i)) ∧
        avgBias (ρ t) (O t) = Real.sqrt (1 - 2 / (n : ℝ)) ∧
        ∀ x i, (ρ t x * O t i).trace = chi i x * (Real.sqrt (1 - 2 / (n : ℝ)) : ℂ)) ∧
      ∀ s ∈ Set.Ioo a b, ∀ t ∈ Set.Ioo a b, s ≠ t → ¬ IsEquivalent (ρ s) (O s) (ρ t) (O t) := by sorry

end Suzuki2026
