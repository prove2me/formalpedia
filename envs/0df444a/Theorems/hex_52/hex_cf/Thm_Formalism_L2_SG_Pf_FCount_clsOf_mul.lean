-- Prove2me | Theorems.hex_52.hex_cf.Thm_Formalism_L2_SG_Pf_FCount_clsOf_mul
-- name    : Formalism.L2.SG.Pf.FCount.clsOf_mul
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T06:29:14.045492+00:00
-- url     : https://prove2.me/theorems/52cffec4-0004-576f-8e5a-3dd7ad5ef384
-- title:
--   FCount: cls Of mul
-- statement:
--   The FCount construction uses the cls Of mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/FiberCountTh.lean#L52-L166
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/FiberCountTh.lean#L52-L166

import Definitions.hex_1c.hex_f8.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_FiberCount
import Definitions.hex_64.hex_c1.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_LocOrbCut
import Definitions.hex_8d.hex_9a.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_LocOrbSumGlue
import Definitions.hex_8e.hex_f3.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_FiberCountTh
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_13.hex_10.Thm_Formalism_NormUnitaryCountingLemmas_Final_h2

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.FCount
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.LocalSplitGroups Formalism.L2.SG.TermDef Formalism.L2.SG.DataCut
  Formalism.L2.SG.LsDatumB Formalism.L2.SG.Pf.PCount
open Classical ValuativeRel
open scoped Matrix
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  {E : Type} [CommRing E] [Algebra F E] [TopologicalSpace E] [MeasurableSpace E] (Mp : Loc.Model F E) {m : ℕ}

theorem Formalism.L2.SG.Pf.FCount.clsOf_mul (X A Ai B Bi : Matrix (Fin (m + 1)) (Fin (m + 1)) E)
    (hA : ∀ i j, A i j ∈ Mp.R) (hAi : ∀ i j, Ai i j ∈ Mp.R) (hB : ∀ i j, B i j ∈ Mp.R)
    (hBi : ∀ i j, Bi i j ∈ Mp.R) (h1 : A * Ai = 1) (h2 : Ai * A = 1) (h3 : B * Bi = 1) (h4 : Bi * B = 1)
    (hAl : ∀ i, A i (Fin.last m) = if i = Fin.last m then 1 else 0)
    (hBl : ∀ j, Bi (Fin.last m) j = if j = Fin.last m then 1 else 0) :
    clsOf Mp (A * X * B) = clsOf Mp X := by sorry
