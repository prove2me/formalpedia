-- Prove2me | Theorems.hex_7c.hex_c7.Thm_Formalism_MainNotions_BridgeLemma_tie_isId_inS
-- name    : Formalism.MainNotions.BridgeLemma.tie_isId_inS
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T19:03:32.39659+00:00
-- url     : https://prove2.me/theorems/7cc7a9a3-b2b1-5192-bb10-f54c06fd02bb
-- title:
--   Bridge Lemma: tie is Id in S
-- statement:
--   The Bridge Lemma construction uses the tie is Id in S property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/BruhatCellsKronecker/SplittingAdmissibleOfTermData.lean#L91-L106
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/BruhatCellsKronecker/SplittingAdmissibleOfTermData.lean#L91-L106

import Definitions.hex_23.hex_e6.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_OwnEvIntro
import Definitions.hex_ec.hex_f3.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LatticeGluingRadicals
import Definitions.hex_5d.hex_0b.Def_Formalism_SharpRestriction_CuspSpanNormBounds_PExtra
import Definitions.hex_0b.hex_26.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_SplittingAdmissibleOfTermData
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.BridgeLemma
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.LatticeGluingRadicals NumberField Module
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} (X : TermTie D)

theorem Formalism.MainNotions.BridgeLemma.tie_isId_inS (X : TermTie D) {u u' : D.what₂.Word} (t : D.s.Term u u') (h : D.s.isId t) : D.s.inS t := by sorry
