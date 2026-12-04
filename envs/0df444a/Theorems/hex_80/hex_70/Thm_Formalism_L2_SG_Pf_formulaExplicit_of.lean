-- Prove2me | Theorems.hex_80.hex_70.Thm_Formalism_L2_SG_Pf_formulaExplicit_of
-- name    : Formalism.L2.SG.Pf.formulaExplicit_of
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T18:40:26.307935+00:00
-- url     : https://prove2.me/theorems/8070dd63-2f2f-5c5f-97ff-25b9e740ebbe
-- title:
--   Pf: formula Explicit of
-- statement:
--   The Pf construction uses the formula Explicit of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/DualFamilyCounting/Assemble.lean#L158-L247
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/DualFamilyCounting/Assemble.lean#L158-L247

import Mathlib
import Definitions.hex_bb.hex_45.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_StepsR
import Definitions.hex_3d.hex_3d.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_Assemble
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Module Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.LocalSplitGroups Formalism.L2.SG.CntLocal
open Classical ValuativeRel
noncomputable section
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf
open Formalism.HermitianLattices.Ext.L3 Formalism.L2.SG.Pf.Cnt Formalism.L2.SG.Pf.Asm
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable [Fact Formalism.HermitianLattices.Ext.L3.HermRepUnram]

theorem Formalism.L2.SG.Pf.formulaExplicit_of (h0 : HostDict) (h1 : RatPair) (h2 : PerpDef) (h3 : MMChar)
    (h4 : RowsGroupoid) (h5 : DensAll) (h6 : NormMM) (g7 : GlueExists) (g9 : GlueMass) :
    FormulaExplicit := by sorry
