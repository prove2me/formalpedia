-- Prove2me | Theorems.hex_aa.hex_cd.Thm_P2M_GroundTheory_Heights__Heights_ChowlaSelberg_HeckeRatioInvariant_discriminant_eq_of_coe_eq_f9d74e04a998
-- name    : P2M_GroundTheory_Heights__Heights_ChowlaSelberg_HeckeRatioInvariant_discriminant_eq_of_coe_eq_f9d74e04a998
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T08:11:28.14464+00:00
-- url     : https://prove2.me/theorems/aacd6210-941e-50b7-826f-b28c0d95b5f0
-- title:
--   P2 M Ground Theory Heights  Heights Chowla Selberg Hecke Ratio Invariant discriminant eq of coe eq f9d74e04a998: P2 M Ground Theory Heights  Heights Chowla Selberg Hecke Ratio Invariant discriminant e
-- statement:
--   The P2 M Ground Theory Heights  Heights Chowla Selberg Hecke Ratio Invariant discriminant eq of coe eq f9d74e04a998 construction uses the P2 M Ground Theory Heights  Heights Chowla Selberg Hecke Ratio Invariant discriminant eq of coe eq f9d74e04a998 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ChowlaSelberg/PHeckeRatioInvariant.lean#L25-L31
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ChowlaSelberg/PHeckeRatioInvariant.lean#L25-L31

import Mathlib
import Definitions.hex_34.hex_a6.Def_GroundTheory_HeightsAndTheta_Heights_ChowlaSelberg_HeckeRatioInvariant
import Definitions.hex_0d.hex_62.Def_GroundTheory_HeightsAndTheta_Heights_ChowlaSelberg_PHeckeRatioInvariant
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
open UpperHalfPlane ModularForm
open scoped MatrixGroups
noncomputable section
open GroundTheory.Heights₂.Heights.ChowlaSelberg.HeckeRatioInvariant

theorem P2M_GroundTheory_Heights__Heights_ChowlaSelberg_HeckeRatioInvariant_discriminant_eq_of_coe_eq_f9d74e04a998 (a b c d : ℤ) (hdet : a * d - b * c = 1) {z w : ℍ}
    (h : (w : ℂ) = ((a : ℂ) * z + b) / ((c : ℂ) * z + d)) :
    discriminant w = ((c : ℂ) * z + d) ^ 12 * discriminant z := by sorry

alias «GroundTheory».«Heights₂».«Heights».«ChowlaSelberg».«HeckeRatioInvariant».«discriminant_eq_of_coe_eq» := P2M_GroundTheory_Heights__Heights_ChowlaSelberg_HeckeRatioInvariant_discriminant_eq_of_coe_eq_f9d74e04a998
