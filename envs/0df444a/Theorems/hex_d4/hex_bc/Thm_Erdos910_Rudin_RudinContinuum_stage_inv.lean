-- Prove2me | Theorems.hex_d4.hex_bc.Thm_Erdos910_Rudin_RudinContinuum_stage_inv
-- name    : Erdos910.Rudin.RudinContinuum.stage_inv
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-13T13:23:34.303596+00:00
-- url     : https://prove2.me/theorems/d4bc4a51-fbc0-583e-a6e2-955f278a9ba5
-- title:
--   The induction hypotheses hold at every countable stage
-- statement:
--   $R$ is a `RudinContinuum`: the abstract interface that §3–4 of Rudin's paper use about the continuum of §1–2 (an indecomposable continuum $I$ with its sections, strips, families $G(S)$, special points, and Lemmas 1–4). For the transfinite construction $\beta \mapsto (A_\beta, Z_\beta, \mathcal K_\beta)$ along an enumeration $g$ of the targets (`stage`), for every $\beta < \omega_1$ the data satisfy H1–H5 (`Inv`), and for all $\alpha \le \beta$ the data at $\alpha$ are contained in those at $\beta$ (`Mono`).
--
--   _Role:_ the transfinite induction of §3, including limit stages.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/erdosmath/blob/2653db2e9421baf04ce87840cfd879d31b2b5924/Problem910/Rudin/Construction.lean#L134-L199

import Mathlib
import Definitions.hex_1d.hex_9a.Def_Rudin_Construction

open Set Metric Topology Cardinal Ordinal Order
open Erdos910
open Erdos910.Rudin
open Erdos910.Rudin.RudinContinuum
variable {E : Type} [MetricSpace E] (R : RudinContinuum E)
variable {R}
variable (R)
variable {R} (g : Ordinal.{0} → R.Tgt)

theorem Erdos910.Rudin.RudinContinuum.stage_inv : ∀ β < ω₁, R.Inv (R.stage g β) ∧ ∀ α ≤ β, Mono (R.stage g α) (R.stage g β) := by sorry
