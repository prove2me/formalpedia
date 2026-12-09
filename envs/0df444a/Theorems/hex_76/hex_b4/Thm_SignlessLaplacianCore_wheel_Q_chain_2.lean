-- Prove2me | Theorems.hex_76.hex_b4.Thm_SignlessLaplacianCore_wheel_Q_chain_2
-- name    : SignlessLaplacianCore.wheel_Q_chain_2
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T09:17:29.017063+00:00
-- url     : https://prove2.me/theorems/76b4461a-c25a-5a7b-a24d-4589bec94f7b
-- title:
--   Wheel Q chain 2 (ARR-2026-60W7YYZ3FY99986R)
-- statement:
--   Formalized theorem `SignlessLaplacianCore.wheel_Q_chain_2` from **Universal Signless Laplacian Smith Normal Forms: Unoriented Incidence 2-Adic Obstruction, Complete Multipartite and Uniform Turan Laws, Exact Fibonacci Wheel SNF, and Chebyshev-Pell Prism and Mobius Ladder Classifications** (`ARR-2026-60W7YYZ3FY99986R`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `src/lean/SignlessLaplacianSNFCore.lean` (`ARR-2026-60W7YYZ3FY99986R`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Universal Signless Laplacian Smith Normal Forms: Unoriented Incidence 2-Adic Obstruction, Complete Multipartite and Uniform Turan Laws, Exact Fibonacci Wheel SN", AIRR.SCIENCE record ARR-2026-60W7YYZ3FY99986R, https://airr.science/papers/ARR-2026-60W7YYZ3FY99986R/ â€” src/lean/SignlessLaplacianSNFCore.lean#L80-L87

import Definitions.hex_78.hex_a0.Def_SignlessLaplacianSNFCore_99986R

open SignlessLaplacianCore

theorem SignlessLaplacianCore.wheel_Q_chain_2 (n : Nat) :
    fib n ∣ (4 * n * fib n) / Nat.gcd (4 * n) (fib n) := by sorry
