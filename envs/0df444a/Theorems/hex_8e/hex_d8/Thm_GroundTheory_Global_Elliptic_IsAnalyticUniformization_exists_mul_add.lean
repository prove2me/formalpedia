-- Prove2me | Theorems.hex_8e.hex_d8.Thm_GroundTheory_Global_Elliptic_IsAnalyticUniformization_exists_mul_add
-- name    : GroundTheory.Global.Elliptic.IsAnalyticUniformization.exists_mul_add
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T09:48:21.380206+00:00
-- url     : https://prove2.me/theorems/8ed8ed32-d8aa-5cf8-969e-b2bfb0f3df14
-- title:
--   Is Analytic Uniformization: exists mul add
-- statement:
--   The Is Analytic Uniformization construction uses the exists mul add property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/ComplexMultiplication/AnalyticUniformizationClassification.lean#L402-L467
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/ComplexMultiplication/AnalyticUniformizationClassification.lean#L402-L467

import Mathlib
import Definitions.hex_fc.hex_ad.Def_GroundTheory_GlobalFields_ComplexMultiplication_AnalyticUniformization
import Definitions.hex_db.hex_c1.Def_GroundTheory_GlobalFields_ComplexMultiplication_AnalyticUniformizationClassification
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open Complex Filter Topology Set WeierstrassCurve GroundTheory.Arith.Abelian
open scoped PeriodPair
noncomputable section
open GroundTheory GroundTheory.Global
open GroundTheory.Global.Elliptic
variable {L L' : PeriodPair} {g : ℂ →+ (weierstrassCurve L').toAffine.Point}

theorem GroundTheory.Global.Elliptic.IsAnalyticUniformization.exists_mul_add (hg : IsAnalyticUniformization L.lattice g) :
    ∃ α c : ℂ, α ≠ 0 ∧
      (fun z ↦ ptX (g z)) =ᶠ[codiscrete ℂ] (fun z ↦ ℘[L'] (α * z + c)) ∧
      (fun z ↦ ptY (g z)) =ᶠ[codiscrete ℂ] (fun z ↦ ℘'[L'] (α * z + c) / 2) := by sorry
