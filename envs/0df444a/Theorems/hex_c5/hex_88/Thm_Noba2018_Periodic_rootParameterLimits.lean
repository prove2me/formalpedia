-- Prove2me | Theorems.hex_c5.hex_88.Thm_Noba2018_Periodic_rootParameterLimits
-- name    : Noba2018.Periodic.rootParameterLimits
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-08T20:04:27.397249+00:00
-- url     : https://prove2.me/theorems/c5889757-4473-51e9-bf71-5b4722d31084
-- title:
--   root Parameter Limits
-- statement:
--   Control the actual smooth-fit candidate and the limit as the Poisson observation rate changes.
-- source:
--   Noba, Pérez, Yamazaki and Yano (2018), support for periodic dividend strategies.

import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Tactic.Linarith

open Filter Set
open scoped Topology
set_option autoImplicit false

/-- The positive root's monotonicity and two limiting regimes follow directly
from its comparison with the exponent, with no global inverse choice. -/

theorem Noba2018.Periodic.rootParameterLimits (ψ Φ : ℝ → ℝ) (q : ℝ) (hq : 0 < q)
    (hroot : ∀ p > 0, 0 < Φ p ∧ ψ (Φ p) = p ∧
      ∀ a ≥ 0, (Φ p < a ↔ p < ψ a)) :
    StrictMonoOn (fun r => Φ (q+r)) (Ici 0) ∧
    Tendsto (fun r => Φ (q+r)) atTop atTop ∧
    Tendsto (fun r => Φ (q+r)) (𝓝[>] (0:ℝ)) (𝓝 (Φ q)) := by sorry
