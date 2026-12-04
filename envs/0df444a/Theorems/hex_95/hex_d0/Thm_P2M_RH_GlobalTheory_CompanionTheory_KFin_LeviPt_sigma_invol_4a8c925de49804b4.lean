-- Prove2me | Theorems.hex_95.hex_d0.Thm_P2M_RH_GlobalTheory_CompanionTheory_KFin_LeviPt_sigma_invol_4a8c925de49804b4
-- name    : P2M_RH_GlobalTheory_CompanionTheory_KFin_LeviPt_sigma_invol_4a8c925de49804b4
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T12:57:54.813266+00:00
-- url     : https://prove2.me/theorems/95d016ce-6847-51ec-b587-0d765d686dce
-- title:
--   P2 M RH Global Theory Companion Theory KFin Levi Pt sigma invol 4a8c925de49804b4: P2 M RH Global Theory Companion Theory KFin Levi Pt sigma invol 4a8c925de49804b4
-- statement:
--   The P2 M RH Global Theory Companion Theory KFin Levi Pt sigma invol 4a8c925de49804b4 construction uses the P2 M RH Global Theory Companion Theory KFin Levi Pt sigma invol 4a8c925de49804b4 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/SpectralGeometry/LocalGlobalProofs/StableLattices/BlockTriangularMemMinimalParabolic.lean#L233-L238
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/SpectralGeometry/LocalGlobalProofs/StableLattices/BlockTriangularMemMinimalParabolic.lean#L233-L238

import Mathlib
import Definitions.hex_47.hex_8e.Def_CompanionTheory_ThickeningEstimates_LieGroupReduction_SiegelCore
import Definitions.hex_49.hex_6f.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_ExistsLevi
import Definitions.hex_e0.hex_1b.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_BlockTriangularMemMinimalParabolic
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

theorem P2M_RH_GlobalTheory_CompanionTheory_KFin_LeviPt_sigma_invol_4a8c925de49804b4 {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
    {σ : E →ₐ[F] E} (h : IsCMExt F E σ) (x : E) : σ (σ x) = x := by sorry

alias «GlobalTheory».«CompanionTheory».«KFin».«LeviPt».«sigma_invol» := P2M_RH_GlobalTheory_CompanionTheory_KFin_LeviPt_sigma_invol_4a8c925de49804b4
