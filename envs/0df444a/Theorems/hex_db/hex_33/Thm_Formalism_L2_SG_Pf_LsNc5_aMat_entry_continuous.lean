-- Prove2me | Theorems.hex_db.hex_33.Thm_Formalism_L2_SG_Pf_LsNc5_aMat_entry_continuous
-- name    : Formalism.L2.SG.Pf.LsNc5.aMat_entry_continuous
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T18:33:34.156192+00:00
-- url     : https://prove2.me/theorems/db33f856-6157-5d83-9deb-6faf78f95b0a
-- title:
--   Ls Nc5: a Mat entry continuous
-- statement:
--   The Ls Nc5 construction uses the a Mat entry continuous property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/DualFamilyCounting/MMatEntryMeasurable.lean#L35-L37
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/DualFamilyCounting/MMatEntryMeasurable.lean#L35-L37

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

theorem Formalism.L2.SG.Pf.LsNc5.aMat_entry_continuous (v : InfinitePlace X.B.I.F) (b a : Fin D.R.rS) :
    Continuous fun s => aMat X v s b a := by sorry
