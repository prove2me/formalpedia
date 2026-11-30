-- Prove2me | Theorems.hex_5b.hex_1d.Thm_Formalism_L2_SG_Pf_LsNc5_mMat_entry_measurable
-- name    : Formalism.L2.SG.Pf.LsNc5.mMat_entry_measurable
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T18:33:35.24314+00:00
-- url     : https://prove2.me/theorems/5b1d87df-dd33-556a-b2a8-f79fc4e1b1bd
-- title:
--   Ls Nc5: m Mat entry measurable
-- statement:
--   The Ls Nc5 construction uses the m Mat entry measurable property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/DualFamilyCounting/MMatEntryMeasurable.lean#L44-L54
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/DualFamilyCounting/MMatEntryMeasurable.lean#L44-L54

import Mathlib
import Definitions.hex_0d.hex_34.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_CovolNOfSteps
import Definitions.hex_fa.hex_fe.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_MMatEntryMeasurable
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.L2.SG.HidaSetting
open scoped ENNReal
open Matrix
noncomputable section
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.LsNc5
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} (X : HidaSetting D) (u : D.what₂.Word)

theorem Formalism.L2.SG.Pf.LsNc5.mMat_entry_measurable (v : InfinitePlace X.B.I.F) (b a : Fin D.R.rS) :
    Measurable fun s => mMat X v s b a := by sorry
