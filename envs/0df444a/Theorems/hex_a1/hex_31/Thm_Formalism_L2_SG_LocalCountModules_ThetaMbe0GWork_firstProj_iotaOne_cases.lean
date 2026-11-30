-- Prove2me | Theorems.hex_a1.hex_31.Thm_Formalism_L2_SG_LocalCountModules_ThetaMbe0GWork_firstProj_iotaOne_cases
-- name    : Formalism.L2.SG.LocalCountModules.ThetaMbe0GWork.firstProj_iotaOne_cases
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T23:18:49.722399+00:00
-- url     : https://prove2.me/theorems/a131161f-1d0c-5895-a6c4-6f2529203f7e
-- title:
--   Theta Mbe0 GWork: first Proj iota One cases
-- statement:
--   The Theta Mbe0 GWork construction uses the first Proj iota One cases property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/ThetaModuleTransport/HeadColumnCoordinates/FormInverseCounting/SecondProjIotaOneEqZero.lean#L22-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/ThetaModuleTransport/HeadColumnCoordinates/FormInverseCounting/SecondProjIotaOneEqZero.lean#L22-L26

import Definitions.hex_63.hex_0d.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_ThetaModuleTransport_HeadColumnCoordinates_FormInverseCounting_DuForm
import Definitions.hex_7c.hex_ef.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_ThetaModuleTransport_HeadColumnCoordinates_FormInverseCounting_SecondProjIotaOneEqZero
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

theorem Formalism.L2.SG.LocalCountModules.ThetaMbe0GWork.firstProj_iotaOne_cases (hs : M.split = some g) (l : Fin (r + 1) → M.R) (i : Ix r) :
    ph1 g (iota1 hs l i : E) = match i with
      | Sum.inl a => ph1 g (l a)
      | Sum.inr a => (ph2 g (l a) - ph1 g (l a)) / (g.q : F) := by sorry
