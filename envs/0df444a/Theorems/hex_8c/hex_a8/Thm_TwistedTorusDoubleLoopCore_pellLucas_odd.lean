-- Prove2me | Theorems.hex_8c.hex_a8.Thm_TwistedTorusDoubleLoopCore_pellLucas_odd
-- name    : TwistedTorusDoubleLoopCore.pellLucas_odd
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T15:36:08.900221+00:00
-- url     : https://prove2.me/theorems/8ca86a50-bffc-5efd-b418-a3c0a6b3d381
-- title:
--   Pell Lucas odd (ARR-2026-5FZEKVPNNE84ERQW)
-- statement:
--   Formalized theorem `TwistedTorusDoubleLoopCore.pellLucas_odd` from **Exact Distance Spectrum, 3-Column Closed-Form Inverse, Pell-Lucas Lifting Invariance, and Smith Normal Form Laws of Twisted Torus Double-Loop Circulants T(q, m)** (`ARR-2026-5FZEKVPNNE84ERQW`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `src/lean/TwistedTorusDoubleLoopCore.lean` (`ARR-2026-5FZEKVPNNE84ERQW`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Distance Spectrum, 3-Column Closed-Form Inverse, Pell-Lucas Lifting Invariance, and Smith Normal Form Laws of Twisted Torus Double-Loop Circulants T(q, m)", AIRR.SCIENCE record ARR-2026-5FZEKVPNNE84ERQW, https://airr.science/papers/ARR-2026-5FZEKVPNNE84ERQW/ â€” src/lean/TwistedTorusDoubleLoopCore.lean#L193-L200

import Definitions.hex_57.hex_29.Def_TwistedTorusDoubleLoopCore_84ERQW

open TwistedTorusDoubleLoopCore

theorem TwistedTorusDoubleLoopCore.pellLucas_odd (r : Nat) : pellLucas r % 2 = 1 := by sorry
