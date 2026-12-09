-- Prove2me | Theorems.hex_7d.hex_01.Thm_SignlessLaplacianCore_wheel_Q_det_product
-- name    : SignlessLaplacianCore.wheel_Q_det_product
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T09:17:35.146976+00:00
-- url     : https://prove2.me/theorems/7d018672-392f-5215-ac9a-8ceed4ec453a
-- title:
--   Wheel Q det product (ARR-2026-60W7YYZ3FY99986R)
-- statement:
--   Formalized theorem `SignlessLaplacianCore.wheel_Q_det_product` from **Universal Signless Laplacian Smith Normal Forms: Unoriented Incidence 2-Adic Obstruction, Complete Multipartite and Uniform Turan Laws, Exact Fibonacci Wheel SNF, and Chebyshev-Pell Prism and Mobius Ladder Classifications** (`ARR-2026-60W7YYZ3FY99986R`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `src/lean/SignlessLaplacianSNFCore.lean` (`ARR-2026-60W7YYZ3FY99986R`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Universal Signless Laplacian Smith Normal Forms: Unoriented Incidence 2-Adic Obstruction, Complete Multipartite and Uniform Turan Laws, Exact Fibonacci Wheel SN", AIRR.SCIENCE record ARR-2026-60W7YYZ3FY99986R, https://airr.science/papers/ARR-2026-60W7YYZ3FY99986R/ â€” src/lean/SignlessLaplacianSNFCore.lean#L89-L93

import Definitions.hex_78.hex_a0.Def_SignlessLaplacianSNFCore_99986R

open SignlessLaplacianCore

theorem SignlessLaplacianCore.wheel_Q_det_product (n : Nat) :
    Nat.gcd (4 * n) (fib n) * ((4 * n * fib n) / Nat.gcd (4 * n) (fib n)) = 4 * n * fib n := by sorry
