-- Prove2me | Theorems.hex_53.hex_c0.Thm_GlobalTheory_CompanionTheory_Ar_Fan_IsPosDef_eq_zero_of_apply_self
-- name    : GlobalTheory.CompanionTheory.Ar.Fan.IsPosDef.eq_zero_of_apply_self
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-12T11:29:33.621315+00:00
-- url     : https://prove2.me/theorems/53c0e54a-0957-54a6-ae6e-ef4d2741d4f4
-- title:
--   Is Pos Def: eq zero of apply self
-- statement:
--   The Is Pos Def construction uses the eq zero of apply self property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/SpectralGeometry/LocalGlobalProofs/ConvexCones/PsdConeDescendsAlongSurjection.lean#L26-L36
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/SpectralGeometry/LocalGlobalProofs/ConvexCones/PsdConeDescendsAlongSurjection.lean#L26-L36

import Mathlib
import Definitions.hex_9b.hex_15.Def_CompanionTheory_SpectralGeometry_CountingDefinitions_VoronoiMeans_VorFunEvalEqFineMean
import Definitions.hex_67.hex_f7.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_ConvexCones_PsdConeDescendsAlongSurjection
import Theorems.hex_c4.hex_80.Thm_GlobalTheory_LocM_TorCheck_eq_zero_of_apply_self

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

theorem GlobalTheory.CompanionTheory.Ar.Fan.IsPosDef.eq_zero_of_apply_self {O : Type} [CommRing O] [IsDomain O] [CharZero O] {P : Type}
    [AddCommGroup P] [Module O P] [Module.Projective O P] {B : P →ₗ[ℤ] P →ₗ[ℤ] ℝ} (h : IsPosDef B) {z : P}
    (hz : B z z = 0) : z = 0 := by sorry
