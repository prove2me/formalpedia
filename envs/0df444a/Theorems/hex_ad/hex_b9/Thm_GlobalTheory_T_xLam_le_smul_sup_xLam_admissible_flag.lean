-- Prove2me | Theorems.hex_ad.hex_b9.Thm_GlobalTheory_T_xLam_le_smul_sup_xLam_admissible_flag
-- name    : GlobalTheory.T.xLam_le_smul_sup_xLam_admissible_flag
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T02:55:06.808135+00:00
-- url     : https://prove2.me/theorems/adb9e3cd-db43-51f6-a5c3-248957025c04
-- title:
--   T: x Lam le smul sup x Lam admissible flag
-- statement:
--   The T construction uses the x Lam le smul sup x Lam admissible flag property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/XLamLeSmulSupXLamAdmissibleFlagStatement.lean#L9-L10
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/XLamLeSmulSupXLamAdmissibleFlagStatement.lean#L9-L10

import Mathlib
import Definitions.hex_69.hex_02.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_XLamLeSmulSupXLamAdmissibleFlag
import Definitions.hex_70.hex_37.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_RowMinor
import Definitions.hex_93.hex_91.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CongruenceAtSplitFrobeniusHolds
import Definitions.hex_dd.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_XLamLeSmulSupXLamAdmissibleFlagStatement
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
attribute [local instance] Formalism.BasicNotions.Host.cmStar
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.xLam_le_smul_sup_xLam_admissible_flag : ∀ (E : Type) [Field E] [NumberField E] [StarRing E] (S : HSpace E) (r : ℕ) (T T' : E) (Λ : Submodule (𝓞 E) S.V) (g : ℕ) (F : LFlag S r T) (F' : LFlag S r T'), IsFixedConv Λ g F → IsFixedConv Λ g F' → IsAdmissible Λ g F F' → XLam Λ F ≤ Ideal.span {(g : 𝓞 E)} • Λ ⊔ XLam Λ F' := by sorry
