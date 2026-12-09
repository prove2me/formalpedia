-- Prove2me | Theorems.hex_54.hex_bc.Thm_TwistedTorusDoubleLoopCore_thm3_even_q_mobius_lifting_parity
-- name    : TwistedTorusDoubleLoopCore.thm3_even_q_mobius_lifting_parity
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T15:36:35.076135+00:00
-- url     : https://prove2.me/theorems/54bc4471-84b4-549d-954a-23c594b7778f
-- title:
--   Thm3 even q mobius lifting parity: THEOREM 3 (Even-q Mobius-Lifting Perron & Pell-Lucas Parity Core):
-- statement:
--   THEOREM 3 (Even-q Mobius-Lifting Perron & Pell-Lucas Parity Core):
--       For every p, r in Nat:
--         (1) tilde_lambda_0(p, 2r) = (2r^2 + 2r - 1) + 2r(p - 1) is always odd;
--         (2) Half Pell-Lucas number H_r is always odd.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `TwistedTorusDoubleLoopCore.thm3_even_q_mobius_lifting_parity` from `src/lean/TwistedTorusDoubleLoopCore.lean` (`ARR-2026-5FZEKVPNNE84ERQW`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Distance Spectrum, 3-Column Closed-Form Inverse, Pell-Lucas Lifting Invariance, and Smith Normal Form Laws of Twisted Torus Double-Loop Circulants T(q, m)", AIRR.SCIENCE record ARR-2026-5FZEKVPNNE84ERQW, https://airr.science/papers/ARR-2026-5FZEKVPNNE84ERQW/ â€” src/lean/TwistedTorusDoubleLoopCore.lean#L202-L211

import Definitions.hex_57.hex_29.Def_TwistedTorusDoubleLoopCore_84ERQW

open TwistedTorusDoubleLoopCore

theorem TwistedTorusDoubleLoopCore.thm3_even_q_mobius_lifting_parity (p r : Nat) :
    (2 * (r * r) + 2 * r - 1 + 2 * r * (p - 1) : Int) % 2 = 1 ∧
    pellLucas r % 2 = 1 := by sorry
