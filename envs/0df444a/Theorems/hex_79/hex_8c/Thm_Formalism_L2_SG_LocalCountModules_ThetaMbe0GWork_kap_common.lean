-- Prove2me | Theorems.hex_79.hex_8c.Thm_Formalism_L2_SG_LocalCountModules_ThetaMbe0GWork_kap_common
-- name    : Formalism.L2.SG.LocalCountModules.ThetaMbe0GWork.kap_common
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T23:51:00.318409+00:00
-- url     : https://prove2.me/theorems/798ca62b-1e3b-5ce6-9159-9b639a671c1d
-- title:
--   Theta Mbe0 GWork: kap common
-- statement:
--   The Theta Mbe0 GWork construction uses the kap common property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/ThetaModuleTransport/HeadColumnCoordinates/DeterminantUnitTheta/LaGLinApply.lean#L37-L51
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/ThetaModuleTransport/HeadColumnCoordinates/DeterminantUnitTheta/LaGLinApply.lean#L37-L51

import Definitions.hex_a6.hex_1c.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_ThetaModuleTransport_HeadColumnCoordinates_DeterminantUnitTheta_FirstQuotientEqZeroIff
import Definitions.hex_d2.hex_af.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_ThetaModuleTransport_HeadColumnCoordinates_DeterminantUnitTheta_LaGLinApply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open ValuativeRel Formalism.MainNotions.S.Loc Formalism.L2.SG.LsDatumA Formalism.L2.SG.LocalCountModules.LocCntCommon
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.LocalCountModules Formalism.L2.SG.LocalCountModules.ThetaMbe0GWork
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
variable {E : Type} [CommRing E] [Algebra F E] [TopologicalSpace E] [MeasurableSpace E]
variable {M : Model F E} {g : SplitG M.L} {r : ℕ}

theorem Formalism.L2.SG.LocalCountModules.ThetaMbe0GWork.kap_common (hs : M.split = some g) (T T' : F) (Zh₁ Zh₂ : Matrix (Fin (r + 1)) (Fin (r + 1)) E)
    (hu₁ : IsUnit Zh₁.det) (hu₂ : IsUnit Zh₂.det) (hK : KapEq Zh₁ Zh₂) :
    kapR (ZZm g Zh₁ T T') = kapR (ZZm g Zh₂ T T') := by sorry
