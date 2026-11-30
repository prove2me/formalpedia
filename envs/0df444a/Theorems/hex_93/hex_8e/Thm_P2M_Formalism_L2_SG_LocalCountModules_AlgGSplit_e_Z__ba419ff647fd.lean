-- Prove2me | Theorems.hex_93.hex_8e.Thm_P2M_Formalism_L2_SG_LocalCountModules_AlgGSplit_e_Z__ba419ff647fd
-- name    : P2M_Formalism_L2_SG_LocalCountModules_AlgGSplit_e_Z__ba419ff647fd
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T03:56:49.236048+00:00
-- url     : https://prove2.me/theorems/938eb8ed-0cbc-5ae5-a007-9db135acccc3
-- title:
--   P2 M Formalism L2 SG Local Count Modules Alg GSplit e Z  ba419ff647fd: P2 M Formalism L2 SG Local Count Modules Alg GSplit e Z  ba419ff647fd
-- statement:
--   The P2 M Formalism L2 SG Local Count Modules Alg GSplit e Z  ba419ff647fd construction uses the P2 M Formalism L2 SG Local Count Modules Alg GSplit e Z  ba419ff647fd property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/ThetaModuleTransport/HeadColumnCoordinates/UnitShiftSplitting/EmbeddingSecondCoefficient.lean#L33-L38
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/ThetaModuleTransport/HeadColumnCoordinates/UnitShiftSplitting/EmbeddingSecondCoefficient.lean#L33-L38

import Definitions.hex_e5.hex_12.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_ThetaModuleTransport_HeadColumnCoordinates_UnitShiftSplitting_SumMulInd
import Definitions.hex_93.hex_ac.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_ThetaModuleTransport_HeadColumnCoordinates_UnitShiftSplitting_EmbeddingSecondCoefficient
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
variable {M : Model F E} {g : SplitG M.L} {r : ℕ} (hs : M.split = some g)
variable {Zh : Matrix (Fin (r + 1)) (Fin (r + 1)) E} {T T' : F} {TT : M.R} {Z Zσ : M.Mat (r + 1)}
include hs

theorem P2M_Formalism_L2_SG_LocalCountModules_AlgGSplit_e_Z__ba419ff647fd (hZ : Zσ.Z.map M.R.subtype = HermSp.ZZplusOf M (Zh.map M.L.cj) T T') (b a : Fin (r + 1)) :
    g.e (Zσ.Z b a : E) = ((g.e (Zh b a)).2 / (g.q : F) - ind r a b * (-T / (g.q : F)),
       -((g.e (Zh a b)).1 / (g.q : F)) - ind r a b * (T' / (g.q : F))) := by sorry

alias «Formalism».«L2».«SG».«LocalCountModules».«AlgGSplit».«e_Zσ» := P2M_Formalism_L2_SG_LocalCountModules_AlgGSplit_e_Z__ba419ff647fd
