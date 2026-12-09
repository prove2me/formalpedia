-- Prove2me | Theorems.hex_c4.hex_eb.Thm_SignlessLaplacianCore_chebU_mono_and_odd
-- name    : SignlessLaplacianCore.chebU_mono_and_odd
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T09:18:16.670153+00:00
-- url     : https://prove2.me/theorems/c4eb8a57-9b6a-5dcb-9987-1774c19f0181
-- title:
--   Cheb U mono and odd: 7. Simultaneous monotonicity and oddness of u_k (hence every odd prism satisfies 4 | s_N)
-- statement:
--   7. Simultaneous monotonicity and oddness of u_k (hence every odd prism satisfies 4 | s_N).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `SignlessLaplacianCore.chebU_mono_and_odd` from `src/lean/SignlessLaplacianSNFCore.lean` (`ARR-2026-60W7YYZ3FY99986R`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Universal Signless Laplacian Smith Normal Forms: Unoriented Incidence 2-Adic Obstruction, Complete Multipartite and Uniform Turan Laws, Exact Fibonacci Wheel SN", AIRR.SCIENCE record ARR-2026-60W7YYZ3FY99986R, https://airr.science/papers/ARR-2026-60W7YYZ3FY99986R/ â€” src/lean/SignlessLaplacianSNFCore.lean#L112-L122

import Definitions.hex_78.hex_a0.Def_SignlessLaplacianSNFCore_99986R

open SignlessLaplacianCore

theorem SignlessLaplacianCore.chebU_mono_and_odd (k : Nat) :
    chebU k ≤ chebU (k + 1) ∧ chebU k % 2 = 1 ∧ chebU (k + 1) % 2 = 1 := by sorry
