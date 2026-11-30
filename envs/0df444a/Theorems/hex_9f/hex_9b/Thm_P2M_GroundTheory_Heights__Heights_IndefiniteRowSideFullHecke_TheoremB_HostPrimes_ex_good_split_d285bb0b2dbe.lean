-- Prove2me | Theorems.hex_9f.hex_9b.Thm_P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_TheoremB_HostPrimes_ex_good_split_d285bb0b2dbe
-- name    : P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_TheoremB_HostPrimes_ex_good_split_d285bb0b2dbe
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T02:21:51.668765+00:00
-- url     : https://prove2.me/theorems/9f9bf12d-e72c-5fc1-8b3d-6610bacedbcb
-- title:
--   P2 M Ground Theory Heights  Heights Indefinite Row Side Full Hecke Theorem B Host Primes ex good split d285bb0b2dbe: P2 M Ground Theory Heights  Heights Indefinite Row Side Full Hecke Theorem B Host P
-- statement:
--   The P2 M Ground Theory Heights  Heights Indefinite Row Side Full Hecke Theorem B Host Primes ex good split d285bb0b2dbe construction uses the P2 M Ground Theory Heights  Heights Indefinite Row Side Full Hecke Theorem B Host Primes ex good split d285bb0b2dbe property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/MultinomialWeights/ExampleLimitPolynomialHypothesis.lean#L443-L444
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/MultinomialWeights/ExampleLimitPolynomialHypothesis.lean#L443-L444

import Mathlib
import Definitions.hex_f3.hex_d5.Def_GroundTheory_HeightsAndTheta_Heights_MultinomialWeights_ExampleLimitPolynomialHypothesis
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.TheoremB
open MvPolynomial Filter Topology
open scoped Classical
noncomputable section
open Shape
open EndData HostPrimes LimitData

theorem P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_TheoremB_HostPrimes_ex_good_split_d285bb0b2dbe : HostPrimes.ex.good 5 ∧ HostPrimes.ex.splits 5 = true := by sorry

alias «GroundTheory».«Heights₂».«Heights».«IndefiniteRowSideFullHecke».«TheoremB».«HostPrimes».«ex_good_split» := P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_TheoremB_HostPrimes_ex_good_split_d285bb0b2dbe
