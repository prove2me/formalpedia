-- Prove2me | Theorems.hex_50.hex_12.Thm_P2M_Formalism_L2_SG_LocalCountModules_LocCntCommon_sends_omP__b39a7819f8a5
-- name    : P2M_Formalism_L2_SG_LocalCountModules_LocCntCommon_sends_omP__b39a7819f8a5
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T21:19:47.392122+00:00
-- url     : https://prove2.me/theorems/5012d628-4570-54b6-883d-11f6663c12bb
-- title:
--   P2 M Formalism L2 SG Local Count Modules Loc Cnt Common sends om P  b39a7819f8a5: P2 M Formalism L2 SG Local Count Modules Loc Cnt Common sends om P  b39a7819f8a5
-- statement:
--   The P2 M Formalism L2 SG Local Count Modules Loc Cnt Common sends om P  b39a7819f8a5 construction uses the P2 M Formalism L2 SG Local Count Modules Loc Cnt Common sends om P  b39a7819f8a5 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/ThetaModuleTransport/HeadColumnCoordinates/SharpSpanCounting/DlRSwapZero.lean#L96-L106
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/ThetaModuleTransport/HeadColumnCoordinates/SharpSpanCounting/DlRSwapZero.lean#L96-L106

import Definitions.hex_50.hex_e6.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_ThetaModuleTransport_HeadColumnCoordinates_SharpSpanCounting_OmPMemSpan
import Definitions.hex_d8.hex_a7.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_ThetaModuleTransport_HeadColumnCoordinates_SharpSpanCounting_DlRSwapZero
import Theorems.hex_ea.hex_bf.Thm_Formalism_L2_SG_LocalCountModules_LocCntCommon_omP_mem

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open ValuativeRel Formalism.MainNotions.S.Loc Formalism.L2.SG.LsDatumA
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.LocalCountModules Formalism.L2.SG.LocalCountModules.LocCntCommon
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
variable {E : Type} [CommRing E] [Algebra F E] [TopologicalSpace E] [MeasurableSpace E]
variable {M : Model F E} {V : Type} [AddCommGroup V] [Module E V] (H : HermSp M V)
variable {r : ℕ}

theorem P2M_Formalism_L2_SG_LocalCountModules_LocCntCommon_sends_omP__b39a7819f8a5 {f₁ f₁' f₂ f₂' : Fin (r + 1) → V} (φ' : H.Wb f₁' ≃ₗ[E] H.Wb f₂')
    (hD₁ : IsUnit (H.Dl f₁ f₁' (r + 1))) (hD₂ : IsUnit (H.Dl f₂ f₂' (r + 1)))
    (hs : H.SendsTo φ'.toLinearMap (M.L.cj (H.Dl f₂ f₂' (r + 1))) (M.L.cj (H.Dl f₁ f₁' (r + 1)))
      (H.om f₁ f₁') (H.om f₂ f₂')) :
    φ' (H.mkW f₁' ⟨omP H f₁' f₁, omP_mem H f₁' f₁ (unit_swap H f₁ f₁' hD₁)⟩) =
      H.mkW f₂' ⟨omP H f₂' f₂, omP_mem H f₂' f₂ (unit_swap H f₂ f₂' hD₂)⟩ := by sorry

alias «Formalism».«L2».«SG».«LocalCountModules».«LocCntCommon».«sends_omP'» := P2M_Formalism_L2_SG_LocalCountModules_LocCntCommon_sends_omP__b39a7819f8a5
