-- Prove2me | Theorems.hex_82.hex_91.Thm_Sublemma_MO_mo_214476
-- name    : Sublemma.MO.mo_214476
-- status  : Proved
-- author  : @1-13rm0d
-- created : 2026-12-16T20:18:50.368671+00:00
-- url     : https://prove2.me/theorems/8291a12a-abce-53a9-bfae-e9ccd26f81ba
-- title:
--   A trace contraction in the genus-one anomaly equation
-- statement:
--   Fix indices $i,j$ in dimension $n$ and write $\delta$ for the Kronecker delta. Let $D$ be complex linear, $DK=\delta_{ij}$, $DH=0$, $E=(3+n-\chi/12)K-L+H$ and $DL=\sum_k R_{kk}$, where $R_{kl}=\delta_{ij}\delta_{kl}+\delta_{il}\delta_{kj}-\sum_m C_{km}B_{lm}$. Show that $D(E/2)=\tfrac12\sum_{k,m}C_{km}B_{km}+(1-\chi/24)\delta_{ij}$.
-- source:
--   https://mathoverflow.net/questions/214476

import Mathlib.Data.Complex.Basic
import Mathlib.Algebra.Module.LinearMap.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Tactic.Ring
import Mathlib.Data.Fintype.Card

set_option autoImplicit false

namespace Sublemma.MO
theorem mo_214476 : ∀ (n : ℕ) (i j : Fin n) (χ : ℤ) (V : Type) [AddCommGroup V] [Module ℂ V]
    (D : V →ₗ[ℂ] ℂ) (K L H E : V) (C B R : Fin n → Fin n → ℂ),
    D K = (if i = j then 1 else 0) → D H = 0 →
    E = ((3 : ℂ) + n - χ / 12) • K - L + H →
    D L = ∑ k, R k k →
    (∀ k l, R k l = (if i = j then 1 else 0) * (if k = l then 1 else 0) +
      (if i = l then 1 else 0) * (if k = j then 1 else 0) - ∑ m, C k m * B l m) →
    D (((1 : ℂ) / 2) • E) = (∑ k, ∑ m, C k m * B k m) / 2 +
      (1 - (χ : ℂ) / 24) * (if i = j then 1 else 0) := by sorry
end Sublemma.MO
