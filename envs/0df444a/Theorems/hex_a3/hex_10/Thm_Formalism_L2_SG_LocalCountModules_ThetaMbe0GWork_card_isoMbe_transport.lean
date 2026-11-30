-- Prove2me | Theorems.hex_a3.hex_10.Thm_Formalism_L2_SG_LocalCountModules_ThetaMbe0GWork_card_isoMbe_transport
-- name    : Formalism.L2.SG.LocalCountModules.ThetaMbe0GWork.card_isoMbe_transport
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T23:04:54.654212+00:00
-- url     : https://prove2.me/theorems/a310c626-f85b-5c7c-9890-df1fa18892ac
-- title:
--   Theta Mbe0 GWork: card iso Mbe transport
-- statement:
--   The Theta Mbe0 GWork construction uses the card iso Mbe transport property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/ThetaModuleTransport/HeadColumnCoordinates/UnitaryGramLifts/ScaleB.lean#L52-L57
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/ThetaModuleTransport/HeadColumnCoordinates/UnitaryGramLifts/ScaleB.lean#L52-L57

import Definitions.hex_da.hex_7d.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_ThetaModuleTransport_HeadColumnCoordinates_UnitaryGramLifts_LiftMemHead
import Definitions.hex_99.hex_2a.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_ThetaModuleTransport_HeadColumnCoordinates_UnitaryGramLifts_ScaleB
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.L2.SG.LocalCountModules.LocCntCommon
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.LocalCountModules Formalism.L2.SG.LocalCountModules.ThetaMbe0GWork
variable {R : Type} [CommRing R] {r : ℕ}

theorem Formalism.L2.SG.LocalCountModules.ThetaMbe0GWork.card_isoMbe_transport {Z₁ Z₂ Z₁' Z₂' : Matrix (Fin (r + 1)) (Fin (r + 1)) R}
    (e₁ : MbMod Z₁ ≃ₗ[R] MbMod Z₁') (e₂ : MbMod Z₂ ≃ₗ[R] MbMod Z₂') (s t v : R) (hs : IsUnit s) (hv : IsUnit v)
    (hb₁ : e₁ (s • bCls Z₁ + t • eCl Z₁) = bCls Z₁') (hb₂ : e₂ (s • bCls Z₂ + t • eCl Z₂) = bCls Z₂')
    (he₁ : e₁ (v • eCl Z₁) = eCl Z₁') (he₂ : e₂ (v • eCl Z₂) = eCl Z₂') :
    Nat.card (IsoMbe Z₁ Z₂) = Nat.card (IsoMbe Z₁' Z₂') := by sorry
