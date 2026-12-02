-- Prove2me | Theorems.hex_c1.hex_56.Thm_DeGiorgi_volume_real_le_to_ennreal
-- name    : DeGiorgi.volume_real_le_to_ennreal
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T16:15:24.959185+00:00
-- url     : https://prove2.me/theorems/c156fb79-af53-529c-86b2-3d1cacae1aba
-- title:
--   De Giorgi: volume real le to ennreal
-- statement:
--   Convert a volume.real inequality to an ENNReal inequality.
--
--   Source: https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/Oscillation/LocalJohnNirenberg.lean#L150-L157
-- source:
--   https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/Oscillation/LocalJohnNirenberg.lean#L150-L157

import Definitions.hex_08.hex_57.Def_DeGiorgi_Oscillation_BMO
import Definitions.hex_29.hex_8d.Def_DeGiorgi_Oscillation_LocalJohnNirenberg
set_option autoImplicit false
noncomputable section
open MeasureTheory Metric Filter Set
open scoped ENNReal NNReal Topology
open DeGiorgi
variable {d : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin d)

theorem DeGiorgi.volume_real_le_to_ennreal {s t : Set E}
    (hs_fin : volume s ≠ ⊤) (ht_fin : volume t ≠ ⊤)
    {θ : ℝ} (hθ : 0 ≤ θ)
    (h : volume.real s ≤ θ * volume.real t) :
    volume s ≤ ENNReal.ofReal θ * volume t := by sorry
