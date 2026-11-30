-- Prove2me | Theorems.hex_96.hex_28.Thm_Formalism_L2_SG_LocalCountModules_AlgGSplit_e_gram
-- name    : Formalism.L2.SG.LocalCountModules.AlgGSplit.e_gram
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T22:53:55.399211+00:00
-- url     : https://prove2.me/theorems/962805a4-a023-5576-b9da-940b0dd0df24
-- title:
--   Alg GSplit: e gram
-- statement:
--   The Alg GSplit construction uses the e gram property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/ThetaModuleTransport/HeadColumnCoordinates/UnitShiftSplitting/SumIndL.lean#L23-L38
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/ThetaModuleTransport/HeadColumnCoordinates/UnitShiftSplitting/SumIndL.lean#L23-L38

import Definitions.hex_54.hex_8e.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_ThetaModuleTransport_HeadColumnCoordinates_UnitShiftSplitting_EmbeddingSecondComponent
import Definitions.hex_9c.hex_79.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_ThetaModuleTransport_HeadColumnCoordinates_UnitShiftSplitting_SumIndL
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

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

theorem Formalism.L2.SG.LocalCountModules.AlgGSplit.e_gram (Zh : Matrix (Fin (r + 1)) (Fin (r + 1)) E) (T T' : F) (i j : Ix r) :
    g.e (gramG (M.L.cj : E →+* E) (algebraMap F E ((g.q : F)⁻¹)) Zh (algebraMap F E T) (algebraMap F E T') i j) =
      match i, j with
      | Sum.inl a, Sum.inl b => (ind r a b * (-T), ind r a b * (-T))
      | Sum.inl a, Sum.inr b => ((g.q : F)⁻¹ * ((g.e (Zh a b)).2 + ind r a b * T),
          (g.q : F)⁻¹ * ((g.e (Zh a b)).1 + ind r a b * T))
      | Sum.inr a, Sum.inl b => ((g.q : F)⁻¹ * ((g.e (Zh b a)).1 + ind r a b * T),
          (g.q : F)⁻¹ * ((g.e (Zh b a)).2 + ind r a b * T))
      | Sum.inr a, Sum.inr b => ((g.q : F)⁻¹ * (g.q : F)⁻¹ *
            (-(g.e (Zh b a)).1 - (g.e (Zh a b)).2 - ind r a b * (T + T')),
          (g.q : F)⁻¹ * (g.q : F)⁻¹ * (-(g.e (Zh b a)).2 - (g.e (Zh a b)).1 - ind r a b * (T + T'))) := by sorry
