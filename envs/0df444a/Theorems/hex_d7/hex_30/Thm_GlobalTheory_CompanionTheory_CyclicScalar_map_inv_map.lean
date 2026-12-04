-- Prove2me | Theorems.hex_d7.hex_30.Thm_GlobalTheory_CompanionTheory_CyclicScalar_map_inv_map
-- name    : GlobalTheory.CompanionTheory.CyclicScalar.map_inv_map
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T17:23:09.923713+00:00
-- url     : https://prove2.me/theorems/d730b960-a2e4-5283-8f37-b487ca798b17
-- title:
--   Cyclic Scalar: map inv map
-- statement:
--   The Cyclic Scalar construction uses the map inv map property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/SpectralGeometry/LocalGlobalProofs/StableLattices/StarProjectionCommute.lean#L16-L19
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/SpectralGeometry/LocalGlobalProofs/StableLattices/StarProjectionCommute.lean#L16-L19

import Mathlib
import Definitions.hex_d3.hex_bd.Def_CompanionTheory_RealGroups_UnitaryAdmissibility_ArchimedeanUnitaryDual_StDefinite
import Definitions.hex_b4.hex_d3.Def_CompanionTheory_HarishChandraModules_KFiniteAnalyticVectors_AdmissibleSmoothVectors_FinOfPI
import Definitions.hex_0e.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HilbertSchurOfAdjointClosed
import Definitions.hex_90.hex_74.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_StarProjectionCommute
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

theorem GlobalTheory.CompanionTheory.CyclicScalar.map_inv_map {G H : Type} [Group G] [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (σ : G →* (H →L[ℂ] H)) (g : G) (x : H) : σ g (σ g⁻¹ x) = x := by sorry
