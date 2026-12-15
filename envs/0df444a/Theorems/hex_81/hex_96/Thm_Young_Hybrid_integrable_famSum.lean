-- Prove2me | Theorems.hex_81.hex_96.Thm_Young_Hybrid_integrable_famSum
-- name    : Young.Hybrid.integrable_famSum
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-15T18:35:00.502993+00:00
-- url     : https://prove2.me/theorems/8196a2ad-605b-5e85-91d8-fbdac86f7919
-- title:
--   Integrability of a family sum
-- statement:
--   If every $f(q,\chi,\theta)$ is integrable, then so is $x\mapsto\sum_{q,\chi,\theta} f(q,\chi,\theta)(x)$.
--
--   **Role.** Part of the Lean formalisation of M. P. Young, *The large sieve for self-dual Eisenstein series of varying levels*, Acta Arith. (2024), arXiv:2208.03358, module `HybridSieve`.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/ErdosMath/blob/b9d9c892bce11f252b6192f50257446213319f31/Young/Young/Hybrid/HybridSieve.lean#L82-L88

import Definitions.hex_20.hex_86.Def_EH_LargeSieve
import Definitions.hex_bb.hex_fa.Def_Young_Hybrid_Discrete
import Definitions.hex_d9.hex_51.Def_Young_Hybrid_Gaussian
import Definitions.hex_2b.hex_d0.Def_Young_Hybrid_HybridSieve
import Mathlib

open Finset ElliottHalberstam MeasureTheory
open Young
open Young.Hybrid
variable {Q k : ℕ}

theorem Young.Hybrid.integrable_famSum {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f : (q : ℕ) → DirichletCharacter ℂ q → DirichletCharacter ℂ k → α → ℝ}
    (hf : ∀ q χ θ, Integrable (f q χ θ) μ) :
    Integrable (fun x ↦ famSum Q k (fun q χ θ ↦ f q χ θ x)) μ := by sorry
