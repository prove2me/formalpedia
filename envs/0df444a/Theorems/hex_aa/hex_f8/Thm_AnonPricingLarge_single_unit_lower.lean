-- Prove2me | Theorems.hex_aa.hex_f8.Thm_AnonPricingLarge_single_unit_lower
-- name    : AnonPricingLarge.single_unit_lower
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-17T20:46:07.304109+00:00
-- url     : https://prove2.me/theorems/aaf82b54-f09d-5e8d-ac73-b04b6a581599
-- title:
--   Single-unit attainability of the Poisson benchmark
-- statement:
--   Single-unit quasi-regular markets in the large-market limit can approach the benchmark arbitrarily closely, where the benchmark is
--   $$V_1=2+\int_1^\infty (1-e^{-Q^*_1(x)})\,dx.$$
--   This is the attainability direction of the limiting revenue characterization.
-- source:
--   Jin and Li, Anonymous Pricing in Large Markets, https://arxiv.org/pdf/2601.16488v1, Sections 3.2–3.4, Lemma 5 and the single-unit case of equation (14), p. 17.

import Definitions.hex_91.hex_8a.Def_AnonPricingLarge_rho
import Definitions.hex_ea.hex_47.Def_AnonPricingLarge_V1
open AnonPricingLarge

theorem AnonPricingLarge.single_unit_lower : ENNReal.ofReal V1 ≤ rho 1 := by sorry
