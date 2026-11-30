-- Prove2me | Theorems.hex_5e.hex_5c.Thm_GlobalTheory_T_sizes_card_TT_le_Nstar_and_rhoP_le_and_bT_le
-- name    : GlobalTheory.T.sizes_card_TT_le_Nstar_and_rhoP_le_and_bT_le
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T02:51:33.951844+00:00
-- url     : https://prove2.me/theorems/5e5c000b-b05a-52eb-bf9f-bc550ac051be
-- title:
--   T: sizes card TT le Nstar and rho P le and b T le
-- statement:
--   The T construction uses the sizes card TT le Nstar and rho P le and b T le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/SzRowTopsBandBottomsStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/SzRowTopsBandBottomsStatement.lean#L7-L8

import Mathlib
import Definitions.hex_dc.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_SzRowTopsBandBottoms
import Definitions.hex_e5.hex_56.Def_Formalism_SharpRestriction_InertJacobiLevels_AsmIface
import Definitions.hex_52.hex_12.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_PairRowIffQdRows
import Definitions.hex_6b.hex_85.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_SzRowTopsBandBottomsStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.LevelStarExponents Formalism.MainNotions Formalism.MainNotions.Inhab GlobalTheory.EX NumberField
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.sizes_card_TT_le_Nstar_and_rhoP_le_and_bT_le : SzRow (fun C D L => ((D.host.TT.card : ℝ) ≤ Nstar L) ∧ (rhoP L C.P.Crho ≤ L.sc.x ^ (-2 : ℝ)) ∧ (∀ t, (L.bT t : ℝ) ≤ L.sc.b' + Nstar L * L.sc.x ^ L.sc.eps * L.LaG * L.sc.b' / D.R.k)) := by sorry
