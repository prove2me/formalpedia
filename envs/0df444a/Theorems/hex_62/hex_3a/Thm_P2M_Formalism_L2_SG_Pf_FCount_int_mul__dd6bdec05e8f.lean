-- Prove2me | Theorems.hex_62.hex_3a.Thm_P2M_Formalism_L2_SG_Pf_FCount_int_mul__dd6bdec05e8f
-- name    : P2M_Formalism_L2_SG_Pf_FCount_int_mul__dd6bdec05e8f
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T11:53:02.032756+00:00
-- url     : https://prove2.me/theorems/623af907-8ac0-5196-a4cd-048f458e506f
-- title:
--   P2 M Formalism L2 SG Pf FCount int mul  dd6bdec05e8f: P2 M Formalism L2 SG Pf FCount int mul  dd6bdec05e8f
-- statement:
--   The P2 M Formalism L2 SG Pf FCount int mul  dd6bdec05e8f construction uses the P2 M Formalism L2 SG Pf FCount int mul  dd6bdec05e8f property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/FiberCountTh.lean#L46-L50
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/FiberCountTh.lean#L46-L50

import Definitions.hex_1c.hex_f8.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_FiberCount
import Definitions.hex_64.hex_c1.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_LocOrbCut
import Definitions.hex_8d.hex_9a.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_LocOrbSumGlue
import Definitions.hex_8e.hex_f3.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_FiberCountTh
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

theorem P2M_Formalism_L2_SG_Pf_FCount_int_mul__dd6bdec05e8f {n : ℕ} {A B : Matrix (Fin n) (Fin n) E} (hA : ∀ i j, A i j ∈ Mp.R) (hB : ∀ i j, B i j ∈ Mp.R) :
    ∀ i j, (A * B) i j ∈ Mp.R := by sorry

alias «Formalism».«L2».«SG».«Pf».«FCount».«int_mul'» := P2M_Formalism_L2_SG_Pf_FCount_int_mul__dd6bdec05e8f
