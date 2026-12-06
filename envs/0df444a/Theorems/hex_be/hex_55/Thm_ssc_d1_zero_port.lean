-- Prove2me | Theorems.hex_be.hex_55.Thm_ssc_d1_zero_port
-- name    : ssc_d1_zero_port
-- status  : Proved
-- author  : @Soh Kumabe
-- created : 2026-12-05T04:56:10.227114+00:00
-- url     : https://prove2.me/theorems/be55e787-f50c-5726-9b05-a8dd34287655
-- title:
--   Entries across different packets are zero at every sample
-- statement:
--   The actual shifted port matrix has zero finite-ring entries between different packets for every interpolation shift and evaluation point.
-- source:
--   OpenAI, The Exponential Time Hypothesis is False (October 25, 2026), Appendix D, Cauchy deformation. https://github.com/openai/math/blob/7ef5c0cc5ca4b0e072b7a050fca09ab24bc6fa3a/preprints/The-Exponential-Time-Hypothesis-is-False-October-25-2026/build/quantitative-contraction.tex

import Definitions.hex_79.hex_68.Def_SscTiles

theorem ssc_d1_zero_port {R K : Type} [CommRing R] [DecidableEq K] {a n : ℕ}
    (hom : Ssc.D1.dyadicIntegers →+* R) (place : Fin n → K × Fin (2^a))
    (shift : Ssc.D1.Grid a) (z : R) (e j : Fin n) (diff : (place e).1≠(place j).1) :
    Ssc.D1.portWeight hom place shift z e j=0 := by sorry
