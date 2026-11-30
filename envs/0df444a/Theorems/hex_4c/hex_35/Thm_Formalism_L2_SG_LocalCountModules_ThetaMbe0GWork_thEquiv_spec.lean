-- Prove2me | Theorems.hex_4c.hex_35.Thm_Formalism_L2_SG_LocalCountModules_ThetaMbe0GWork_thEquiv_spec
-- name    : Formalism.L2.SG.LocalCountModules.ThetaMbe0GWork.thEquiv_spec
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T00:06:29.367124+00:00
-- url     : https://prove2.me/theorems/4c35bd9f-086c-5b2b-b998-ba9d7223a243
-- title:
--   Theta Mbe0 GWork: th Equiv spec
-- statement:
--   The Theta Mbe0 GWork construction uses the th Equiv spec property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/ThetaModuleTransport/HeadColumnCoordinates/DeterminantUnitTheta/FirstQuotientOfQuotientEq.lean#L143-L145
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/ThetaModuleTransport/HeadColumnCoordinates/DeterminantUnitTheta/FirstQuotientOfQuotientEq.lean#L143-L145

import Definitions.hex_d2.hex_af.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_ThetaModuleTransport_HeadColumnCoordinates_DeterminantUnitTheta_LaGLinApply
import Definitions.hex_dc.hex_d9.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_ThetaModuleTransport_HeadColumnCoordinates_DeterminantUnitTheta_FirstQuotientOfQuotientEq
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
variable (hs : M.split = some g) {Z₁ Z₂ : M.Mat (r + 1)} (TT : M.R)

theorem Formalism.L2.SG.LocalCountModules.ThetaMbe0GWork.thEquiv_spec (γ : IsoMbe Z₁.Z Z₂.Z) {v w : Fin (r + 1) → M.R}
    (h : γ.1 (Submodule.Quotient.mk v) = Submodule.Quotient.mk w) :
    thEquiv hs TT γ (mk1 hs Z₁ TT v) = mk1 hs Z₂ TT w := by sorry
