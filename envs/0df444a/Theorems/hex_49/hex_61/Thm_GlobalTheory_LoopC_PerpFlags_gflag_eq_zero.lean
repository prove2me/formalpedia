-- Prove2me | Theorems.hex_49.hex_61.Thm_GlobalTheory_LoopC_PerpFlags_gflag_eq_zero
-- name    : GlobalTheory.LoopC.PerpFlags.gflag_eq_zero
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T00:40:07.532819+00:00
-- url     : https://prove2.me/theorems/4961234a-f066-5d35-98aa-9ec692e82a5a
-- title:
--   Perp Flags: gflag eq zero
-- statement:
--   The Perp Flags construction uses the gflag eq zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/OrthTransversalFlagsInfIsotropicEqBot.lean#L28-L45
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/OrthTransversalFlagsInfIsotropicEqBot.lean#L28-L45

import Mathlib
import Definitions.hex_70.hex_37.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_RowMinor
import Definitions.hex_93.hex_91.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CongruenceAtSplitFrobeniusHolds
import Definitions.hex_43.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MemOfPerpPerp
import Definitions.hex_b0.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_OrthTransversalFlagsInfIsotropicEqBot
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Module Matrix Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.Cnt GlobalTheory.LoopC
open scoped ENNReal Classical
open GlobalTheory GlobalTheory.LoopC GlobalTheory.LoopC.PerpFlags
variable {E : Type} [Field E] [NumberField E] [StarRing E] {S : HSpace E} {r : ℕ}

theorem GlobalTheory.LoopC.PerpFlags.gflag_eq_zero {T T' : E} (F : FlagG S r T) (F' : FlagG S r T') (c : Fin r → E) (hc : c ≠ 0)
    (h : ∀ b, S.hT (∑ a, c a • F.e a) (F'.fvec b) = 0) : Gflag F F' = 0 := by sorry
