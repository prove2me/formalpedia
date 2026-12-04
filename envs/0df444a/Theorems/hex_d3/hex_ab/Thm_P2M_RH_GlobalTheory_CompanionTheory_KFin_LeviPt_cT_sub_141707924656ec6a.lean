-- Prove2me | Theorems.hex_d3.hex_ab.Thm_P2M_RH_GlobalTheory_CompanionTheory_KFin_LeviPt_cT_sub_141707924656ec6a
-- name    : P2M_RH_GlobalTheory_CompanionTheory_KFin_LeviPt_cT_sub_141707924656ec6a
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T12:58:03.862826+00:00
-- url     : https://prove2.me/theorems/d3ab3980-aac0-5e13-8244-82c4830601af
-- title:
--   P2 M RH Global Theory Companion Theory KFin Levi Pt c T sub 141707924656ec6a: P2 M RH Global Theory Companion Theory KFin Levi Pt c T sub 141707924656ec6a
-- statement:
--   The P2 M RH Global Theory Companion Theory KFin Levi Pt c T sub 141707924656ec6a construction uses the P2 M RH Global Theory Companion Theory KFin Levi Pt c T sub 141707924656ec6a property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/SpectralGeometry/LocalGlobalProofs/StableLattices/BlockTriangularMemMinimalParabolic.lean#L19-L20
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/SpectralGeometry/LocalGlobalProofs/StableLattices/BlockTriangularMemMinimalParabolic.lean#L19-L20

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
variable {K : Type} [CommRing K] (c : K →+* K)

theorem P2M_RH_GlobalTheory_CompanionTheory_KFin_LeviPt_cT_sub_141707924656ec6a {m p : Type} (M N : Matrix m p K) : cT c (M - N) = cT c M - cT c N := by sorry

alias «GlobalTheory».«CompanionTheory».«KFin».«LeviPt».«cT_sub» := P2M_RH_GlobalTheory_CompanionTheory_KFin_LeviPt_cT_sub_141707924656ec6a
