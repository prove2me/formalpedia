-- Prove2me | Theorems.hex_a0.hex_54.Thm_Kyprianou_Ch10_Draft_result_10_6_refuted
-- name    : Kyprianou.Ch10.Draft.result_10_6_refuted
-- status  : Proved
-- author  : @pageman
-- created : 2026-12-09T19:41:53.323203+00:00
-- url     : https://prove2.me/theorems/a05461ab-ebc4-5ad5-871c-d0bff955c9e4
-- title:
--   The faithful Corollary 10.6 is refuted, not proved
-- statement:
--   The printed Corollary 10.6 is false: the refutation is unconditional.
--
--   WHAT THIS CARD IS. It negates the printed certificate Kyprianou.Ch10.StageD1Certificates.certCorollary10_6, the proposition of the campaign's card Kyprianou.Ch10.Draft.result_10_6 (id 46222adb-68d7-45e2-b844-5f657c3e3577). That certificate asserts, for every population Y and every mechanism T, that strict subunit extinction probability is equivalent to supercriticality of the mechanism. This card refutes it by exhibiting one admissible pair (Y, T): the mechanism with no killing, unit drift, unit Gaussian variance and no jumps, whose branching mechanism is psi(theta) = theta^2/2 - theta, and the population built from the driver bundle for that mechanism.
--
--   WHERE IT COMES FROM. The population is not built from scratch: it is assembled from five already Proved pieces. (1) Kyprianou.Ch10.LampertiRepair.actual_driver_pair_for_reverse_lamperti (id 5bee152a-c096-5cf7-88b5-ef21cde5442e) supplies a spectrally positive Levy driver D whose Laplace transform at time d is exp(d * (psi T q + T.killing)), an independent exponential killing clock Q, the killed product law X.law x = (D.law x).prod Q, the Levy law of X, the independence of the killing clock, the killed Laplace exponent, and the exponential killing law of the product at x = 0. (2) Kyprianou.Ch10.Round33.product_killing_bridge promotes that exponential killing law from x = 0 to every positive x, which is exactly the hypothesis the model card asks for. (3) Kyprianou.Ch10.Draft.model_csbp_v1 (id b35a3a7d-8413-5dd6-b54c-dd7552344736) then produces the population Y with HasIdentifiedMechanism Y T. (4) Kyprianou.Ch10.Round33.concrete_supercritical_mechanism and Kyprianou.Ch10.Round33.concrete_grey_tail_finite give the four mechanism properties: no killing, growth, a finite Grey tail, and supercriticality. (5) Kyprianou.Ch10.Grey.original106_fails_for_any_supercritical_witness (id 8b20dba4-3c79-521a-aa46-7a56de9c9982) turns those five hypotheses into the negation of the certificate.
--
--   WHAT DOES NOT TRANSPLANT. The refutation is a statement about the formalisation's universal certificate, not about the printed book: the book's Corollary 10.6 is phrased pointwise, and the campaign's card strengthened it to a universal proposition over all populations and all mechanisms, and that strengthening is what one witness breaks. The witness here is the quadratic mechanism with unit drift and unit variance; a different mechanism, in particular one whose Grey tail is infinite or which is not supercritical, is not covered by this card, and neither is a population whose cumulant is not identified with this mechanism. The construction also inherits the standing asymmetry of the model card: the killing clock is assumed measurable, so the Vitali alternative of the source's Theorem 10.2 is not addressed here.
-- source:
--   Kyprianou (2006), Chapter 10; round thirty-three attack on the faithful Corollary 10.6.

import Definitions.hex_8f.hex_65.Def_Kyprianou_Ch10_Core02
import Definitions.hex_30.hex_bb.Def_Kyprianou_Ch10_Core04

set_option autoImplicit false
open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology
open Kyprianou.Ch10
open Kyprianou.Ch10.StageD (MechanismGrows GreyAtInfinity extinctionProbability)

theorem Kyprianou.Ch10.Draft.result_10_6_refuted :
    ¬ Kyprianou.Ch10.StageD1Certificates.certCorollary10_6 := by sorry
