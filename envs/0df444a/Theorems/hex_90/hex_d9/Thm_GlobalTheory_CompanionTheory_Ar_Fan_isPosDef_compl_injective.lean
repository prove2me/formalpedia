-- Prove2me | Theorems.hex_90.hex_d9.Thm_GlobalTheory_CompanionTheory_Ar_Fan_isPosDef_compl_injective
-- name    : GlobalTheory.CompanionTheory.Ar.Fan.isPosDef_compl_injective
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-12T11:20:37.56181+00:00
-- url     : https://prove2.me/theorems/90d930ad-ca64-5f41-a4ad-b390c321d8c6
-- title:
--   Fan: is Pos Def compl injective
-- statement:
--   The Fan construction uses the is Pos Def compl injective property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/SpectralGeometry/LocalGlobalProofs/ConvexCones/PsdConeAddMem.lean#L48-L50
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/SpectralGeometry/LocalGlobalProofs/ConvexCones/PsdConeAddMem.lean#L48-L50

import Mathlib
import Definitions.hex_9b.hex_15.Def_CompanionTheory_SpectralGeometry_CountingDefinitions_VoronoiMeans_VorFunEvalEqFineMean
import Definitions.hex_b4.hex_1f.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_ConvexCones_PsdConeAddMem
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
variable {X₁ X₂ : Type} [AddCommGroup X₁] [AddCommGroup X₂]

theorem GlobalTheory.CompanionTheory.Ar.Fan.isPosDef_compl_injective {Y : Type} [AddCommGroup Y] {C : X₁ →ₗ[ℤ] X₁ →ₗ[ℤ] ℝ} (h : IsPosDef C)
    (j : Y →ₗ[ℤ] X₁) (hj : Function.Injective j) : IsPosDef (C.compl₁₂ j j) := by sorry
