-- Prove2me | Theorems.hex_bf.hex_57.Thm_GroundTheory_Automorphic_GodementJacquet_hasSum_geom_poly
-- name    : GroundTheory.Automorphic.GodementJacquet.hasSum_geom_poly
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T15:21:47.664447+00:00
-- url     : https://prove2.me/theorems/bf5784b6-dbea-5554-84c1-309693431d6a
-- title:
--   Godement Jacquet: has Sum geom poly
-- statement:
--   The Godement Jacquet construction uses the has Sum geom poly property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2/GJFEBlockConv.lean#L15-L90
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2/GJFEBlockConv.lean#L15-L90

import Mathlib
import Definitions.hex_9d.hex_42.Def_GroundTheory_AutomorphicForms_GL2_IsAddHaarMeasureMatrixMeasureFinSq
import Definitions.hex_9d.hex_43.Def_GroundTheory_AutomorphicForms_GL2_GJFEBlockConv
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
set_option linter.unusedSectionVars false
open GroundTheory GroundTheory.Automorphic
open GroundTheory.Automorphic.GodementJacquet
open GLnLocal MeasureTheory Measure Polynomial ValuativeRel
open scoped NNReal ENNReal

theorem GroundTheory.Automorphic.GodementJacquet.hasSum_geom_poly {β : ℂ} (hβ : β ≠ 0) (e : ℕ) {P : ℤ → ℂ[X]} {j₀ j₁ : ℤ} (hj : j₀ ≤ j₁)
    (h0 : ∀ j < j₀, P j = 0) (h1 : ∀ j ≥ j₁, P j = P j₁) :
    ∃ (Pn : ℂ[X]) (N : ℕ), ∀ x : ℂ, x ≠ 0 → ‖β * x ^ e‖ < 1 →
      HasSum (fun j : ℤ => (β * x ^ e) ^ j * (P j).eval x)
        (Pn.eval x / (x ^ N * (1 - β * x ^ e))) := by sorry
