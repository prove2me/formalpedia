-- Prove2me | Theorems.hex_d2.hex_3e.Thm_P06EdgeParityTheorem
-- name    : P06EdgeParityTheorem
-- status  : Proved
-- author  : @hao jia
-- created : 2026-12-12T19:26:42.234603+00:00
-- url     : https://prove2.me/theorems/d23ee0e1-8b24-5e4e-b7cc-c116441be485
-- title:
--   Exact minimum marked support in one binary incidence kernel but not another
-- statement:
--   For finite multigraphs $H,G$ on common edge IDs with marked edge $e$, the minimum size of a support containing $e$ with zero $H$ boundary but nonzero $G$ boundary equals the double-cover search value. For each $G$ vertex take $1+\min(Q,D+C)$ and then minimize over vertices: $Q$ is the requested-parity route, $D$ the ordinary route and $C$ the shortest odd closed walk anywhere. Unavailable alternatives are discarded; if none exist the answer is `none`. Equivalence holds for every budget, including loops and disconnected components.
-- source:
--   P06 marked-edge reverse incidence-kernel problem, 12 December 2026, parity-cover distance reduction.

import Mathlib.Data.Fintype.Basic
import Definitions.hex_ba.hex_5c.Def_P06EdgeParity

theorem P06EdgeParityTheorem : ∀ (V W : Type) [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W] (I : P06EdgeParity.Instance V W), I.Exact := by sorry
