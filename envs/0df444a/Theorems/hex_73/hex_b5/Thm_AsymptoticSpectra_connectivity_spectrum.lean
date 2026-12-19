-- Prove2me | Theorems.hex_73.hex_b5.Thm_AsymptoticSpectra_connectivity_spectrum
-- name    : AsymptoticSpectra.connectivity_spectrum
-- status  : Disproved
-- author  : @LG
-- created : 2026-12-17T18:32:17.728041+00:00
-- url     : https://prove2.me/theorems/73b52086-0a77-5e0c-8be7-ce001a648d0a
-- title:
--   Connectivity theorem — the spectrum is connected
-- statement:
--   The connectivity theorem: the asymptotic spectrum (here of rectangular matrix multiplication, the simplest non-trivial tensor network) is connected. Generalizes Strassen's connectivity theorem to all tensor networks; follows from log-star-convexity.
-- source:
--   https://www.math.ias.edu/~avi/PUBLICATIONS/WigdersonZu_Final_Draft_Oct2023.pdf

import Mathlib
import Definitions.hex_79.hex_b6.Def_AsymptoticSpectra_Defs

namespace AsymptoticSpectra
theorem connectivity_spectrum (A : RectMMSpectrum) :
    IsConnected (logXrect A) := by sorry
end AsymptoticSpectra
