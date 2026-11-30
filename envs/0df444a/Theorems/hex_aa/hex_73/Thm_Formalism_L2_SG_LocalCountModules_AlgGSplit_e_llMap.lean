-- Prove2me | Theorems.hex_aa.hex_73.Thm_Formalism_L2_SG_LocalCountModules_AlgGSplit_e_llMap
-- name    : Formalism.L2.SG.LocalCountModules.AlgGSplit.e_llMap
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T22:54:11.249263+00:00
-- url     : https://prove2.me/theorems/aa73327d-92d9-5dec-a5b3-fe0e14512bda
-- title:
--   Alg GSplit: e ll Map
-- statement:
--   The Alg GSplit construction uses the e ll Map property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/ThetaModuleTransport/HeadColumnCoordinates/UnitShiftSplitting/SumIndL.lean#L55-L68
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/ThetaModuleTransport/HeadColumnCoordinates/UnitShiftSplitting/SumIndL.lean#L55-L68

import Definitions.hex_54.hex_8e.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_ThetaModuleTransport_HeadColumnCoordinates_UnitShiftSplitting_EmbeddingSecondComponent
import Definitions.hex_9c.hex_79.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_ThetaModuleTransport_HeadColumnCoordinates_UnitShiftSplitting_SumIndL
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open ValuativeRel Formalism.MainNotions.S.Loc Formalism.L2.SG.LsDatumA Formalism.L2.SG.LocalCountModules.LocCntCommon Formalism.L2.SG.LocalCountModules.ThetaMbe0GWork
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.LocalCountModules Formalism.L2.SG.LocalCountModules.AlgGSplit
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
variable {E : Type} [CommRing E] [Algebra F E] [TopologicalSpace E] [MeasurableSpace E]
variable {M : Model F E} {g : SplitG M.L} {r : ℕ}
variable (hs : M.split = some g)

theorem Formalism.L2.SG.LocalCountModules.AlgGSplit.e_llMap (Z : M.Mat (r + 1)) (TT : M.R) (m : Fin (r + 1) → M.R) (b : Fin (r + 1)) :
    g.e ((llMap hs Z TT m b : M.R) : E) =
      (∑ a, (g.e (Z.Z b a : E)).1 * (g.e (m a : E)).1 -
          (if b = Fin.last r then (g.e (TT : E)).1 *
            (((g.e (m (Fin.last r) : E)).1 - (g.e (m (Fin.last r) : E)).2) / (g.q : F)) else 0),
        ∑ a, (g.e (Z.Z b a : E)).2 * (g.e (m a : E)).2 -
          (if b = Fin.last r then (g.e (TT : E)).2 *
            (((g.e (m (Fin.last r) : E)).1 - (g.e (m (Fin.last r) : E)).2) / (g.q : F)) else 0)) := by sorry
