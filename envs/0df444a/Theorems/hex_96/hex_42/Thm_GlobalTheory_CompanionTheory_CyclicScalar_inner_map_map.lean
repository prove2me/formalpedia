-- Prove2me | Theorems.hex_96.hex_42.Thm_GlobalTheory_CompanionTheory_CyclicScalar_inner_map_map
-- name    : GlobalTheory.CompanionTheory.CyclicScalar.inner_map_map
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T17:22:21.752578+00:00
-- url     : https://prove2.me/theorems/9642779c-6fd1-5e3a-a3a5-bd734a8f6c47
-- title:
--   Cyclic Scalar: inner map map
-- statement:
--   The Cyclic Scalar construction uses the inner map map property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/SpectralGeometry/LocalGlobalProofs/StableLattices/StarProjectionCommute.lean#L11-L14
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/SpectralGeometry/LocalGlobalProofs/StableLattices/StarProjectionCommute.lean#L11-L14

import Mathlib
import Definitions.hex_d3.hex_bd.Def_CompanionTheory_RealGroups_UnitaryAdmissibility_ArchimedeanUnitaryDual_StDefinite
import Definitions.hex_b4.hex_d3.Def_CompanionTheory_HarishChandraModules_KFiniteAnalyticVectors_AdmissibleSmoothVectors_FinOfPI
import Definitions.hex_0e.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HilbertSchurOfAdjointClosed
import Definitions.hex_90.hex_74.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_StarProjectionCommute
import Theorems.hex_9e.hex_09.Thm_GlobalTheory_AutMult_inner_map_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CompanionTheory.D.gk.admitted (stdPoly)
open GlobalTheory.AutomorphicL2Unitary
open scoped InnerProductSpace
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.CyclicScalar

theorem GlobalTheory.CompanionTheory.CyclicScalar.inner_map_map {G H : Type} [Group G] [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (σ : G →* (H →L[ℂ] H)) (hσ : ∀ g v, ‖σ g v‖ = ‖v‖) (g : G) (x y : H) :
    ⟪σ g x, σ g y⟫_ℂ = ⟪x, y⟫_ℂ := by sorry
