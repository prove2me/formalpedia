-- Prove2me | Theorems.hex_57.hex_29.Thm_P06FrobShiftTheorem
-- name    : P06FrobShiftTheorem
-- status  : Proved
-- author  : @hao jia
-- created : 2026-12-12T19:07:14.508387+00:00
-- url     : https://prove2.me/theorems/57299a85-2bcf-5fcd-b5c2-8fe1192159c3
-- title:
--   Exact source-degree separation $1$ versus $2^{k-1}$ under recursive squaring substitution
-- statement:
--   Let $k\ge1$ and introduce $y_0=x, y_1,\ldots,y_k$. With slots $y_{i+1}+y_i^2$ and $y_i^2+y_i$ for $0\le i<k$, the minimum source degree of a formal lift of $y_k+y_0$ is one. Substituting $y_i=x^{2^i}$ kills all gate equations and leaves the target $x^{2^k}+x$. With only $x$ and the slot $Z=x^2+x$ allowed, its exact minimum source degree is $2^{k-1}$. This is a comparison for a fixed formal target after literal substitution, not a refutation lower bound for arbitrary CNFs.
-- source:
--   P06, recursive substitution of acyclic squaring definitions, 12 December 2026, calculation at 15:49 UTC.

import Definitions.hex_dc.hex_3d.Def_P06FrobShift

theorem P06FrobShiftTheorem : ∀ k : ℕ, 0 < k →
    (∀ i : Fin k, MvPolynomial.bind₁ (P06FrobShift.expand k)
      (P06FrobShift.chain k (.inr (true, i))) = 0) ∧
    MvPolynomial.bind₁ (P06FrobShift.expand k)
      (MvPolynomial.X (Fin.last k) + MvPolynomial.X 0 : P06FrobShift.Poly (P06FrobShift.Input k)) =
      P06FrobShift.x ^ (2 ^ k) + P06FrobShift.x ∧
    IsLeast {d | P06FrobShift.kept k d} 1 ∧
    IsLeast {d | P06FrobShift.reduced k d} (2 ^ (k - 1)) := by sorry
