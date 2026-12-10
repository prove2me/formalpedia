-- Prove2me | Theorems.hex_ca.hex_8a.Thm_Formalism_MainNotions_Ext_Lw_closed_rankTiesF_C2S
-- name    : Formalism.MainNotions.Ext.Lw.closed_rankTiesF_C2S
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-09T20:42:15.481843+00:00
-- url     : https://prove2.me/theorems/ca8a16bc-99c9-59f0-ad13-87bdd3886130
-- title:
--   Lw: closed rank Ties F C2 S
-- statement:
--   The Lw construction uses the closed rank Ties F C2 S property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GlobalSchurBounds/GlobalRankLatticeProofs/UnitTraceSumBounds/ClosedRankTiesFC2S.lean#L20-L21
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GlobalSchurBounds/GlobalRankLatticeProofs/UnitTraceSumBounds/ClosedRankTiesFC2S.lean#L20-L21

import Definitions.hex_ff.hex_28.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_UnitTraceSumBounds_RankConditionsOfLayerTwo
import Definitions.hex_a2.hex_86.Def_Formalism_LocalToGlobal_ClassS
import Definitions.hex_eb.hex_f3.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_UnitTraceSumBounds_ClosedRankTiesFC2S
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.Ext Formalism.MainNotions.Ext.Lw
open NumberField IsDedekindDomain Matrix Formalism.UG Formalism.L2.Forms Formalism.BasicNotions
open scoped TensorProduct

theorem Formalism.MainNotions.Ext.Lw.closed_rankTiesF_C2S : Closed Formalism.L2.LinkedFamiliesLevelClass fun Fm _ => RankTiesF Fm := by sorry
