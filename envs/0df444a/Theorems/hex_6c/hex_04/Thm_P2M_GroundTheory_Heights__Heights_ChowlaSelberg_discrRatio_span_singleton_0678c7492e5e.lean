-- Prove2me | Theorems.hex_6c.hex_04.Thm_P2M_GroundTheory_Heights__Heights_ChowlaSelberg_discrRatio_span_singleton_0678c7492e5e
-- name    : P2M_GroundTheory_Heights__Heights_ChowlaSelberg_discrRatio_span_singleton_0678c7492e5e
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T08:03:01.712299+00:00
-- url     : https://prove2.me/theorems/6c04223c-378c-58ec-a980-351e7d4a1386
-- title:
--   P2 M Ground Theory Heights  Heights Chowla Selberg discr Ratio span singleton 0678c7492e5e: P2 M Ground Theory Heights  Heights Chowla Selberg discr Ratio span singleton 0678c7492e5e
-- statement:
--   The P2 M Ground Theory Heights  Heights Chowla Selberg discr Ratio span singleton 0678c7492e5e construction uses the P2 M Ground Theory Heights  Heights Chowla Selberg discr Ratio span singleton 0678c7492e5e property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ChowlaSelberg/PWIdealPrincipal.lean#L53-L62
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ChowlaSelberg/PWIdealPrincipal.lean#L53-L62

import Mathlib
import Definitions.hex_67.hex_77.Def_GroundTheory_HeightsAndTheta_Heights_ChowlaSelberg_Statements
import Definitions.hex_37.hex_e4.Def_GroundTheory_HeightsAndTheta_Heights_ChowlaSelberg_PWIdealPrincipal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.ChowlaSelberg
open NumberField GroundTheory.Global GroundTheory.Global.Elliptic
open scoped nonZeroDivisors
noncomputable section
variable {K : Type} [Field K] [NumberField K]

theorem P2M_GroundTheory_Heights__Heights_ChowlaSelberg_discrRatio_span_singleton_0678c7492e5e (σ : K →+* ℂ) (L : PeriodPair) (hL : latticeEnd L = cmRing σ)
    (a : 𝓞 K) (ha : a ≠ 0) :
    discrRatio σ L.lattice (FractionalIdeal.mk0 K (spanNZ a ha)) = σ (algebraMap (𝓞 K) K a) ^ 12 := by sorry

alias «GroundTheory».«Heights₂».«Heights».«ChowlaSelberg».«discrRatio_span_singleton» := P2M_GroundTheory_Heights__Heights_ChowlaSelberg_discrRatio_span_singleton_0678c7492e5e
