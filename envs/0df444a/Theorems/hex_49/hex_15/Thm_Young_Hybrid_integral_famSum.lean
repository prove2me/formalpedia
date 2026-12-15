-- Prove2me | Theorems.hex_49.hex_15.Thm_Young_Hybrid_integral_famSum
-- name    : Young.Hybrid.integral_famSum
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-15T18:35:00.552749+00:00
-- url     : https://prove2.me/theorems/4915d8ba-b935-5439-84e2-7da40fb5937d
-- title:
--   Integral of a family sum
-- statement:
--   If every $f(q,\chi,\theta)$ is integrable, then the integral of the (finite) family sum equals the family sum of the integrals.
--
--   **Role.** Part of the Lean formalisation of M. P. Young, *The large sieve for self-dual Eisenstein series of varying levels*, Acta Arith. (2024), arXiv:2208.03358, module `HybridSieve`.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/ErdosMath/blob/b9d9c892bce11f252b6192f50257446213319f31/Young/Young/Hybrid/HybridSieve.lean#L69-L80

import Definitions.hex_20.hex_86.Def_EH_LargeSieve
import Definitions.hex_bb.hex_fa.Def_Young_Hybrid_Discrete
import Definitions.hex_d9.hex_51.Def_Young_Hybrid_Gaussian
import Definitions.hex_2b.hex_d0.Def_Young_Hybrid_HybridSieve
import Mathlib

open Finset ElliottHalberstam MeasureTheory
open Young
open Young.Hybrid
variable {Q k : ℕ}

theorem Young.Hybrid.integral_famSum {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f : (q : ℕ) → DirichletCharacter ℂ q → DirichletCharacter ℂ k → α → ℝ}
    (hf : ∀ q χ θ, Integrable (f q χ θ) μ) :
    ∫ x, famSum Q k (fun q χ θ ↦ f q χ θ x) ∂μ = famSum Q k (fun q χ θ ↦ ∫ x, f q χ θ x ∂μ) := by sorry
