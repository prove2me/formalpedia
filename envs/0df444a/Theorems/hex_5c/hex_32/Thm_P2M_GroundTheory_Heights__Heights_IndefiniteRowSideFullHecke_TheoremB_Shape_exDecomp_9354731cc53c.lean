-- Prove2me | Theorems.hex_5c.hex_32.Thm_P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_TheoremB_Shape_exDecomp_9354731cc53c
-- name    : P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_TheoremB_Shape_exDecomp_9354731cc53c
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T02:21:37.778202+00:00
-- url     : https://prove2.me/theorems/5c321e8a-f2df-5e56-9bac-1c0417e4cfde
-- title:
--   P2 M Ground Theory Heights  Heights Indefinite Row Side Full Hecke Theorem B Shape ex Decomp 9354731cc53c: P2 M Ground Theory Heights  Heights Indefinite Row Side Full Hecke Theorem B Shape ex Decomp
-- statement:
--   The P2 M Ground Theory Heights  Heights Indefinite Row Side Full Hecke Theorem B Shape ex Decomp 9354731cc53c construction uses the P2 M Ground Theory Heights  Heights Indefinite Row Side Full Hecke Theorem B Shape ex Decomp 9354731cc53c property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/MultinomialWeights/ExampleLimitPolynomialHypothesis.lean#L493-L502
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/MultinomialWeights/ExampleLimitPolynomialHypothesis.lean#L493-L502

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

theorem P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_TheoremB_Shape_exDecomp_9354731cc53c :
    Shape.ex.IsDecomp
      (∑ k : Fin Shape.ex.N, ∑ τ, Shape.ex.pSum ((k : ℕ) + 1) τ * Shape.exDecompQ k τ)
      Shape.exDecompQ := by sorry

alias «GroundTheory».«Heights₂».«Heights».«IndefiniteRowSideFullHecke».«TheoremB».«Shape».«exDecomp» := P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_TheoremB_Shape_exDecomp_9354731cc53c
