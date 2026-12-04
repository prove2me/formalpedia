-- Prove2me | Theorems.hex_b4.hex_02.Thm_Formalism_L2_SG_Pf_LocOrbCut_sub_intUp
-- name    : Formalism.L2.SG.Pf.LocOrbCut.sub_intUp
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T06:50:26.759519+00:00
-- url     : https://prove2.me/theorems/b402dd63-56d5-5680-8593-757a570f4c88
-- title:
--   Loc Orb Cut: sub int Up
-- statement:
--   The Loc Orb Cut construction uses the sub int Up property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/LocOrbCut.lean#L431-L434
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/LocOrbCut.lean#L431-L434

import Definitions.hex_a5.hex_78.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_LocOrbSumPf
import Definitions.hex_64.hex_c1.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_LocOrbCut
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.LocOrbCut
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.LocalSplitGroups Formalism.L2.SG.TermDef Formalism.L2.SG.DataCut MeasureTheory
open Formalism.L2.SG.LsDatumB Formalism.L2.SG.Pf.LocOrbSumPf
open Classical ValuativeRel
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
variable {E : Type} [CommRing E] [Algebra F E] [TopologicalSpace E] [MeasurableSpace E]
variable [IsTopologicalRing E]

theorem Formalism.L2.SG.Pf.LocOrbCut.sub_intUp (M : Loc.Model F E) {k n : ℕ} (h : k = n) {A : Matrix (Fin n) (Fin n) E}
    (hA : Formalism.DoubleCosetMeasures.IsUpUni A) (hI : Formalism.DoubleCosetMeasures.IsInt M.R A) :
    Formalism.MainNotions.S.TieN.IntUp M (A.submatrix (finCongr h) (finCongr h)) := by sorry
