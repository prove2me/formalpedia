-- Prove2me | Theorems.hex_62.hex_bf.Thm_Formalism_L2_SG_Pf_PCount_zzplusOf_mul_up
-- name    : Formalism.L2.SG.Pf.PCount.zzplusOf_mul_up
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T13:35:10.791567+00:00
-- url     : https://prove2.me/theorems/62bff5fd-9e06-501f-bb60-fd4bd58bbd9f
-- title:
--   PCount: zzplus Of mul up
-- statement:
--   The PCount construction uses the zzplus Of mul up property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/ZzPlusSecondProjection.lean#L218-L236
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/ZzPlusSecondProjection.lean#L218-L236

import Definitions.hex_38.hex_5a.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_PartnerCountP
import Definitions.hex_3c.hex_69.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_PcIntGen
import Definitions.hex_79.hex_c8.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_ZzPlusSecondProjection
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.PCount
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.LocalSplitGroups Formalism.L2.SG.TermDef Formalism.L2.SG.DataCut
  Formalism.L2.SG.LsDatumB
open Classical ValuativeRel
open Formalism.L2.SG.Pf.AtPt Formalism.L2.SG.TermLoc
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {F E : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [CommRing E] [Algebra F E]
  [TopologicalSpace E] [MeasurableSpace E] {M : Loc.Model F E} {r : ℕ}

theorem Formalism.L2.SG.Pf.PCount.zzplusOf_mul_up {g : Loc.SplitG M.L} (hM : M.split = some g) (Zh V : Matrix (Fin (r + 1)) (Fin (r + 1)) E)
    (T T' : F) (hV : IsUp V) :
    Loc.HermSp.ZZplusOf M (Zh * V) T T' =
      glue g.e 1 (V.map (p2 g.e)).transpose * Loc.HermSp.ZZplusOf M Zh T T' * glue g.e (V.map (p1 g.e)) 1 := by sorry
