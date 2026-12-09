-- Prove2me | Theorems.hex_93.hex_3d.Thm_Noba2021_Bridges_stieltjesRestartCanonical
-- name    : Noba2021.Bridges.stieltjesRestartCanonical
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-09T16:32:21.569565+00:00
-- url     : https://prove2.me/theorems/933d1009-5ca4-599f-8a4d-08289f5c0cdd
-- title:
--   Canonical reflection of an actual policy restarted at a finite anchor
-- statement:
--   Restrict both reflecting Stieltjes measures strictly after the anchor; their cumulative increments are the unique Skorokhod regulators for the shifted driver.
-- source:
--   Noba (2021), support for optimal double-barrier strategies.

import Theorems.hex_e1.hex_64.Thm_Noba2021_Bridges_restartDriverPath
import Theorems.hex_e4.hex_a3.Thm_Noba2021_Bridges_restartReflectedPath
import Theorems.hex_db.hex_84.Thm_Noba2021_Bridges_largerBandCanonicalMatch
import Mathlib
open MeasureTheory Set Filter
open Kyprianou.Ch08.StorageV2.DeterministicConstruction
open scoped ENNReal Topology
set_option autoImplicit false

theorem Noba2021.Bridges.stieltjesRestartCanonical (Y : ℝ → ℝ) (s b : ℝ) (hs : 0 ≤ s) (hY : PathHyp Y b)
    (L R : StieltjesFunction ℝ)
    (hB : ∀ t, Y t-L t+R t ∈ Icc 0 b)
    (hL : L.measure {t | Y t-L t+R t < b} = 0)
    (hR : R.measure {t | 0 < Y t-L t+R t} = 0) :
    let Z (t : ℝ) := Y (max s t)+(-L s+R s)
    ∀ t ≥ s, L t-L s = Lst Z b t ∧ R t-R s = Rst Z b t := by sorry
