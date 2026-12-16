-- Prove2me | Theorems.hex_82.hex_86.Thm_Chemotaxis_M3Counterexample_minimalSensitivitySecondJet_eq
-- name    : Chemotaxis.M3Counterexample.minimalSensitivitySecondJet_eq
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-12-15T22:57:38.163035+00:00
-- url     : https://prove2.me/theorems/82861c1f-a0b0-5c5c-a42e-026fd1d46b35
-- title:
--   Exact second derivative of the sensitivity
-- statement:
--   Let $\chi$ denote the real-valued chemotactic sensitivity along the branch, with derivatives taken with respect to the branch parameter at its base value $0$. With $\pi$ denoting the usual circle constant, one has
--   $$
--   \chi''(0)=-\frac{6\pi^4+37\pi^2+25}{24\pi^2(\pi^2+1)}.
--   $$
--
--   This formula gives the exact second-order sensitivity derivative at the base point.
-- source:
--   Chemotaxis/Paper3/MinimalSteadyWADirection.lean, lines 1794-1805, Chemotaxis Lean formalization, commit 061d14ba9daa3a7c1e52ddb97cc45d8ea77b7fb2

import Definitions.hex_64.hex_50.Def_Chemotaxis_Paper3_MinimalSteadyWADirection
import Mathlib

set_option maxSynthPendingDepth 3

open Chemotaxis
open Chemotaxis.M3Counterexample
open Chemotaxis.Wiener
open scoped Topology

theorem Chemotaxis.M3Counterexample.minimalSensitivitySecondJet_eq :
    minimalSensitivitySecondJet =
      -(6 * Real.pi ^ 4 + 37 * Real.pi ^ 2 + 25) /
        (24 * Real.pi ^ 2 * (Real.pi ^ 2 + 1)) := by sorry
