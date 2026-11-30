-- Prove2me | Theorems.hex_8f.hex_f6.Thm_Formalism_L2_SG_Pf_NcS_SplitSk_splitOm_of
-- name    : Formalism.L2.SG.Pf.NcS.SplitSk.splitOm_of
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T18:43:31.296046+00:00
-- url     : https://prove2.me/theorems/8ff613e8-2830-5fde-872f-8087cdb28c35
-- title:
--   Split Sk: split Om of
-- statement:
--   The Split Sk construction uses the split Om of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/DualFamilyCounting/NcSSplitSk.lean#L278-L375
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/DualFamilyCounting/NcSSplitSk.lean#L278-L375

import Mathlib
import Definitions.hex_f0.hex_c9.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_NcSplitS
import Definitions.hex_75.hex_fd.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_NcSSplitSk
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.NcS Formalism.L2.SG.Pf.NcS.SplitSk
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.SG.Sub Formalism.L2.SG.Measures Formalism.L2.SG.Volumes Formalism.L2.SG.LocVol
  NumberField IsDedekindDomain MeasureTheory
open scoped TensorProduct

theorem Formalism.L2.SG.Pf.NcS.SplitSk.splitOm_of (h0 : AdTup) (h1 : OmDecomp) (h2 : OmFinVol) : Formalism.L2.SG.Pf.NcSplitS.SplitOm := by sorry
