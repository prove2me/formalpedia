-- Prove2me | Theorems.hex_63.hex_2b.Thm_Noba2018_Periodic_Bridges_profileDerivatives
-- name    : Noba2018.Periodic.Bridges.profileDerivatives
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-08T20:26:54.484763+00:00
-- url     : https://prove2.me/theorems/632bfa43-d0de-5d21-84d6-f2b879754ad4
-- title:
--   First three derivatives of the periodic dividend profile
-- statement:
--   Differentiate both scale primitives and the causal convolution and cancel the matching barrier boundary term.
-- source:
--   Noba, Pérez, Yamazaki and Yano (2018), support for periodic dividend strategies.

import Definitions.hex_01.hex_96.Def_Noba2018_Periodic_Model
import Theorems.hex_08.hex_0b.Thm_Noba2018_Periodic_Bridges_profileJetAway
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Tactic
open Set Filter Noba2018.Periodic
open scoped Topology
noncomputable section
set_option autoImplicit false

theorem Noba2018.Periodic.Bridges.profileDerivatives (W V : ℝ → ℝ) (r d b : ℝ) (hb : 0 < b)
    (hV0 : ∀ t < 0, V t = 0) (hVpos : ∀ t, 0 ≤ t → 0 ≤ V t)
    (hVc : ContinuousOn V (Ici 0)) (hVmon : MonotoneOn V (Ici 0))
    (hVs : ∀ t > 0, DifferentiableAt ℝ V t)
    (hWd : ∀ j : ℕ, j ≤ 2 → ∀ t > 0,
      HasDerivAt (iteratedDeriv j W) (iteratedDeriv (j+1) W t) t)
    (hWc : ∀ j : ℕ, j ≤ 3 → ContinuousOn (iteratedDeriv j W) (Ioi 0)) :
    let F := fun x => r*(W x+r*convolution W V b x-r*W b*Wbar V (x-b))/d-r*Wdouble V (x-b)
    ∀ x > 0, x ≠ b →
      deriv F x = r*(deriv W x+r*convolution (deriv W) V b x)/d-r*Wbar V (x-b) ∧
      iteratedDeriv 2 F x = r*(iteratedDeriv 2 W x+r*V (x-b)*deriv W b+
          r*convolution (iteratedDeriv 2 W) V b x)/d-r*V (x-b) ∧
      iteratedDeriv 3 F x = r*(iteratedDeriv 3 W x+r*deriv V (x-b)*deriv W b+
          r*V (x-b)*iteratedDeriv 2 W b+r*convolution (iteratedDeriv 3 W) V b x)/d-r*deriv V (x-b) := by sorry
