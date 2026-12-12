-- Prove2me | Theorems.hex_86.hex_d1.Thm_GlobalTheory_CompanionTheory_Ar_Fan_diag_eq_zero_iff_of_isPosDef
-- name    : GlobalTheory.CompanionTheory.Ar.Fan.diag_eq_zero_iff_of_isPosDef
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-12T11:20:40.229522+00:00
-- url     : https://prove2.me/theorems/86d17bb3-be41-583f-acc5-61e20b3c1556
-- title:
--   Fan: diag eq zero iff of is Pos Def
-- statement:
--   The Fan construction uses the diag eq zero iff of is Pos Def property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/SpectralGeometry/LocalGlobalProofs/ConvexCones/PsdConeExistsMaximalSupport.lean#L24-L42
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/SpectralGeometry/LocalGlobalProofs/ConvexCones/PsdConeExistsMaximalSupport.lean#L24-L42

import Mathlib
import Definitions.hex_9b.hex_15.Def_CompanionTheory_SpectralGeometry_CountingDefinitions_VoronoiMeans_VorFunEvalEqFineMean
import Definitions.hex_55.hex_dc.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_ConvexCones_PsdConeExistsMaximalSupport
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open NumberField ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.TorRef GlobalTheory.PolFan GlobalTheory.PolCell GlobalTheory.CompanionTheory.Ar.Fan
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Fan

theorem GlobalTheory.CompanionTheory.Ar.Fan.diag_eq_zero_iff_of_isPosDef {X₁ : Type} [AddCommGroup X₁] {B : X₁ →ₗ[ℤ] X₁ →ₗ[ℤ] ℝ} (h : IsPosDef B) (z : X₁) :
    B z z = 0 ↔ z ∈ Submodule.torsion ℤ X₁ := by sorry
