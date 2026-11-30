-- Prove2me | Theorems.hex_5d.hex_6b.Thm_MarkovScattering_PositiveReturnCertificate_probe_mode
-- name    : MarkovScattering.PositiveReturnCertificate.probe_mode
-- status  : Proved
-- author  : @jleeg
-- created : 2026-11-30T04:02:30.427244+00:00
-- url     : https://prove2.me/theorems/5d6b308c-1526-54b1-9603-860550a09310
-- title:
--   Four-setting response of a single pole
-- statement:
--   For every real candidate r and pole c below one, the four-setting probe of that one mode equals a positive-denominator multiple of (c-r) squared.
-- source:
--   https://github.com/gahljust/markov-scattering-proofs/blob/45bd0fd033cb157d155bc20c6c71dd09b4ed55f6/MarkovScattering/PositiveReturnCertificate.lean#L49-L67

import Definitions.hex_60.hex_c8.Def_MarkovScattering_PositiveReturnCertificate
open MarkovScattering.PositiveReturnCertificate
open scoped BigOperators

theorem MarkovScattering.PositiveReturnCertificate.probe_mode (r c : ℝ) (hc : c < 1) :
    probe r (mode c) =
      (c-r)^2 / ((1-(1/4)*c) * (1-(1/2)*c) * (1-(3/4)*c) * (1-c)) := by sorry
