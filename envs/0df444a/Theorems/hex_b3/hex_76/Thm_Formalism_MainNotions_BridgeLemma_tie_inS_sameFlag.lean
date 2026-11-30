-- Prove2me | Theorems.hex_b3.hex_76.Thm_Formalism_MainNotions_BridgeLemma_tie_inS_sameFlag
-- name    : Formalism.MainNotions.BridgeLemma.tie_inS_sameFlag
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T19:03:31.13515+00:00
-- url     : https://prove2.me/theorems/b376505d-7547-5e0d-9d00-cffc974a64e3
-- title:
--   Bridge Lemma: tie in S same Flag
-- statement:
--   The Bridge Lemma construction uses the tie in S same Flag property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/BruhatCellsKronecker/ClauseAOfIdentityFlag.lean#L54-L75
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/BruhatCellsKronecker/ClauseAOfIdentityFlag.lean#L54-L75

import Definitions.hex_0b.hex_26.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_SplittingAdmissibleOfTermData
import Definitions.hex_bf.hex_b6.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_ClauseAOfIdentityFlag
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
variable {D : D7}

theorem Formalism.MainNotions.BridgeLemma.tie_inS_sameFlag (X : TermTie D) {u u' : D.what₂.Word} (t : D.s.Term u u') (h : D.s.inS t) :
    FrobeniusProjectedBounds.SameFlag (X.fl t) (X.fl' t) := by sorry
