-- Prove2me | Theorems.hex_78.hex_5d.Thm_WeilConjectures_TraceFormula_Finiteness_etale_quotient_radical_of_domain
-- name    : WeilConjectures.TraceFormula.Finiteness.etale_quotient_radical_of_domain
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-02T03:32:12.163037+00:00
-- url     : https://prove2.me/theorems/785d1612-833f-5686-a7a0-24f1b20508c4
-- title:
--   The reduced boundary is étale over a perfect field
-- statement:
--   For $k$ perfect, $D$ as in `FinitenessRadGenPerf` and $g\ne0$ in $k[X]$, the quotient of the integral closure of $k[X]$ in $D$ by the radical of $g$ is étale over $k$.
-- source:
--   Auxiliary construction of this formalization; no literature source is cited. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib

open Polynomial TensorProduct
variable (k F : Type) [Field k] [Field F] [Algebra k F] [Algebra k[X] F]
  [IsScalarTower k k[X] F] [Algebra (RatFunc k) F] [IsScalarTower k[X] (RatFunc k) F]
  [FiniteDimensional (RatFunc k) F] [Algebra.IsSeparable (RatFunc k) F]
variable (D : Type) [CommRing D] [IsDomain D] [Algebra k D] [Algebra k[X] D]
  [IsScalarTower k k[X] D] [Algebra.FiniteType k[X] D]
omit [Field F] [Algebra k F] [Algebra k[X] F] [IsScalarTower k k[X] F] [Algebra (RatFunc k) F]
  [IsScalarTower k[X] (RatFunc k) F] [FiniteDimensional (RatFunc k) F]
  [Algebra.IsSeparable (RatFunc k) F]

theorem WeilConjectures.TraceFormula.Finiteness.etale_quotient_radical_of_domain [PerfectField k] (g : k[X]) (hg : g ≠ 0) :
    Algebra.Etale k (integralClosure k[X] D ⧸
      (Ideal.span {algebraMap k[X] (integralClosure k[X] D) g}).radical) := by sorry
