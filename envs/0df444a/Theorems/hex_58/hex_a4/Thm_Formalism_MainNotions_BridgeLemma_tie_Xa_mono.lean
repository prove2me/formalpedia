-- Prove2me | Theorems.hex_58.hex_a4.Thm_Formalism_MainNotions_BridgeLemma_tie_Xa_mono
-- name    : Formalism.MainNotions.BridgeLemma.tie_Xa_mono
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T19:03:36.895688+00:00
-- url     : https://prove2.me/theorems/58a48922-7cd2-510c-a211-1b6338320eef
-- title:
--   Bridge Lemma: tie Xa mono
-- statement:
--   The Bridge Lemma construction uses the tie Xa mono property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/BruhatCellsKronecker/ClauseAOfIdentityFlag.lean#L15-L16
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/BruhatCellsKronecker/ClauseAOfIdentityFlag.lean#L15-L16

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
variable {E : Type} [Field E] [NumberField E] [StarRing E] {S : HSpace E} {r : ℕ} {T T' : E}

theorem Formalism.MainNotions.BridgeLemma.tie_Xa_mono (F : FlagG S r T) {a b : ℕ} (h : a ≤ b) : F.Xa a ≤ F.Xa b := by sorry
