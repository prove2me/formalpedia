-- Prove2me | Theorems.hex_54.hex_38.Thm_Formalism_MainNotions_BridgeLemma_r_Dl_zero
-- name    : Formalism.MainNotions.BridgeLemma.r_Dl_zero
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T19:00:18.970125+00:00
-- url     : https://prove2.me/theorems/543828eb-3857-54d0-843f-d5df714a7025
-- title:
--   Bridge Lemma: r Dl zero
-- statement:
--   The Bridge Lemma construction uses the r Dl zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/BruhatCellsKronecker/PairTermsOfFlagRigidity.lean#L517-L529
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/BruhatCellsKronecker/PairTermsOfFlagRigidity.lean#L517-L529

import Definitions.hex_23.hex_e6.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_OwnEvIntro
import Definitions.hex_9e.hex_d0.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_NcardPrimesOverOfSplitsCompl
import Definitions.hex_c2.hex_5d.Def_Formalism_SharpRestriction_CuspSpanNormBounds_FrobeniusProjectedBounds
import Definitions.hex_ec.hex_f3.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LatticeGluingRadicals
import Definitions.hex_7d.hex_52.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_PairTermsOfFlagRigidity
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
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.S NumberField
open scoped InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open Formalism.MainNotions.S.Lat Module
variable {E : Type} [Field E] [NumberField E] [StarRing E] {S : HSpace E} {r : ℕ}

theorem Formalism.MainNotions.BridgeLemma.r_Dl_zero {T T' : E} (F : FlagG S r T) (F' : FlagG S r T') (h : F'.Xplus = F.Xplus) (hr : 0 < r) (l : ℕ)
    (hl : 0 < l) : Dl F F' l = 0 := by sorry
