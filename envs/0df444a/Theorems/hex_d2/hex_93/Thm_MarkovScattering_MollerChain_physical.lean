-- Prove2me | Theorems.hex_d2.hex_93.Thm_MarkovScattering_MollerChain_physical
-- name    : MarkovScattering.MollerChain.physical
-- status  : Proved
-- author  : @jleeg
-- created : 2026-11-30T04:26:09.341509+00:00
-- url     : https://prove2.me/theorems/d293c3c8-d783-5fd0-bf21-1f89a7cade2e
-- title:
--   Stochastic kernel and excess return factor at physical massless Møller kinematics
-- statement:
--   For $s+t+u=0$ with $t,u<0$, the three-state kernel at channel weights $-t,-u$ is a stochastic matrix and its specified excess normalization is $s^2/(tu)$.
-- source:
--   https://github.com/gahljust/markov-scattering-proofs/blob/18240441a036a321cbd5009628ec1ff3f990ac4f/original-lean-4.24/MarkovScattering/MollerChain.lean#L181-L189

import Definitions.hex_33.hex_b3.Def_MarkovScattering_MollerKernel
open MarkovScattering.MollerChain MarkovScattering.MollerChain.State

theorem MarkovScattering.MollerChain.physical (s t u : ℝ) (hs : s + t + u = 0) (ht : t < 0) (hu : u < 0) :
    (-t) + (-u) = s ∧ (∀ x y, 0 ≤ Q (-t) (-u) x y) ∧ (∀ x, ∑ y, Q (-t) (-u) x y = 1) ∧
      T (-t) (-u) - 1 = s ^ 2 / (t * u) := by sorry
