-- Prove2me | Theorems.hex_8b.hex_44.Thm_WoodallTropicalFarkas_three_corner_chain_identity
-- name    : WoodallTropicalFarkas.three_corner_chain_identity
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T19:45:31.326865+00:00
-- url     : https://prove2.me/theorems/8b44c852-0f66-51db-b8b2-a48fa287c7e2
-- title:
--   Three corner chain identity: Theorem 12 (3-Corner Chain Exact Identity at tau = 3 WITH ARBITRARY SINK BLOCK b2 >= 0):
-- statement:
--   Theorem 12 (3-Corner Chain Exact Identity at tau = 3 WITH ARBITRARY SINK BLOCK b2 >= 0):
--       On the 3-chain (0,0) < (1,0) < (1,1) (A_2 = empty, b_2 arbitrary),
--       3 * Phi = Md(01,1) + Md(03,0) + Md(13,2) - rho
--                 + (m03 + m10 + m31 + c00 + c11 + c32) + (b2 + 2*m12 + m32).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `WoodallTropicalFarkas.three_corner_chain_identity` from `src/WoodallTropicalFarkas.lean` (`ARR-2026-2X9SNW6SCQ801TVZ`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Automatic Hall Surplus, Exact Tropical Farkas Duality, and the Sharp (tau, rho) Realizability Phase Boundary for Woodall's Conjecture", AIRR.SCIENCE record ARR-2026-2X9SNW6SCQ801TVZ, https://airr.science/papers/ARR-2026-2X9SNW6SCQ801TVZ/ â€” src/WoodallTropicalFarkas.lean#L192-L219

import Definitions.hex_f6.hex_9b.Def_WoodallTropicalFarkas_801TVZ

open WoodallTropicalFarkas

theorem WoodallTropicalFarkas.three_corner_chain_identity
    (m00 m01 m02 m03 m10 m11 m12 m13 m30 m31 m32 m33 : Int)
    (n0 n1 n3 : Int)
    (c00 c01 c02 c10 c11 c12 c30 c31 c32 : Int)
    (b0 b1 b2 b3 rho : Int)
    (hc0 : c00 + c10 + c30 = rho)
    (hc1 : c01 + c11 + c31 = rho)
    (hc2 : c02 + c12 + c32 = rho)
    (hs0 : m00 + m01 + m02 + m03 = 3 * n0 + 4 * (c00 + c01 + c02))
    (hs1 : m10 + m11 + m12 + m13 = 3 * n1 + 4 * (c10 + c11 + c12))
    (hs3 : m30 + m31 + m32 + m33 = 3 * n3 + 4 * (c30 + c31 + c32))
    (ht0 : m00 + m10 + m30 = 3 * b0)
    (ht1 : m01 + m11 + m31 = 3 * b1)
    (ht2 : m02 + m12 + m32 = 3 * b2)
    (ht3 : m03 + m13 + m33 = 3 * b3) :
    3 * ((m10 + m12 + m30 + m31 + m32) + (b1 + b2 + 2 * b3) - (n1 + 2 * n3)
         - (2 * c10 + c11 + c12 + 3 * c30 + 3 * c31 + 2 * c32)) =
    ((n0 + c00 + 2 * c01 + c02) + (n1 + c10 + 2 * c11 + c12) - (b0 + b1) + (m30 + m31))
    + ((n0 + 2 * c00 + c01 + c02) + (n3 + 2 * c30 + c31 + c32) - (b0 + b3) + (m10 + m13))
    + ((n1 + c10 + c11 + 2 * c12) + (n3 + c30 + c31 + 2 * c32) - (b1 + b3) + (m01 + m03))
    - rho
    + (m03 + m10 + m31 + c00 + c11 + c32)
    + (b2 + 2 * m12 + m32) := by sorry
