-- Prove2me | Theorems.hex_49.hex_b9.Thm_P2M_RH_GlobalTheory_CompanionTheory_KFin_LeviPt_cT_map_inclR_6dab79a022a9c1e9
-- name    : P2M_RH_GlobalTheory_CompanionTheory_KFin_LeviPt_cT_map_inclR_6dab79a022a9c1e9
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T12:57:34.331648+00:00
-- url     : https://prove2.me/theorems/49b94511-ef74-5ef1-8695-dcb9505e601a
-- title:
--   P2 M RH Global Theory Companion Theory KFin Levi Pt c T map incl R 6dab79a022a9c1e9: P2 M RH Global Theory Companion Theory KFin Levi Pt c T map incl R 6dab79a022a9c1e9
-- statement:
--   The P2 M RH Global Theory Companion Theory KFin Levi Pt c T map incl R 6dab79a022a9c1e9 construction uses the P2 M RH Global Theory Companion Theory KFin Levi Pt c T map incl R 6dab79a022a9c1e9 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/SpectralGeometry/LocalGlobalProofs/StableLattices/BlockTriangularMemMinimalParabolic.lean#L251-L254
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/SpectralGeometry/LocalGlobalProofs/StableLattices/BlockTriangularMemMinimalParabolic.lean#L251-L254

import Mathlib
import Definitions.hex_47.hex_8e.Def_CompanionTheory_ThickeningEstimates_LieGroupReduction_SiegelCore
import Definitions.hex_49.hex_6f.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_ExistsLevi
import Definitions.hex_e0.hex_1b.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_BlockTriangularMemMinimalParabolic
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.AdelicU GlobalTheory.SiegelSet CompanionTheory.ThKR GlobalTheory.CompanionTheory.KFin
open Formalism.UG (cT)
open scoped TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.KFin GlobalTheory.CompanionTheory.KFin.LeviPt

theorem P2M_RH_GlobalTheory_CompanionTheory_KFin_LeviPt_cT_map_inclR_6dab79a022a9c1e9 {F E : Type} [Field F] [Field E] [Algebra F E] (A : Type) [CommRing A] [Algebra F A]
    (σ : E →ₐ[F] E) {a b : ℕ} (N : Matrix (Fin a) (Fin b) E) :
    cT (sigR A σ) (N.map (inclR (F := F) A)) = (cT (σ : E →+* E) N).map (inclR (F := F) A) := by sorry

alias «GlobalTheory».«CompanionTheory».«KFin».«LeviPt».«cT_map_inclR» := P2M_RH_GlobalTheory_CompanionTheory_KFin_LeviPt_cT_map_inclR_6dab79a022a9c1e9
