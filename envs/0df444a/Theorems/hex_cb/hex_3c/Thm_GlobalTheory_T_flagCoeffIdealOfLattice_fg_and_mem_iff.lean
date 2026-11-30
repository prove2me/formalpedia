-- Prove2me | Theorems.hex_cb.hex_3c.Thm_GlobalTheory_T_flagCoeffIdealOfLattice_fg_and_mem_iff
-- name    : GlobalTheory.T.flagCoeffIdealOfLattice_fg_and_mem_iff
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T02:34:02.160129+00:00
-- url     : https://prove2.me/theorems/cb3c5d9b-2f62-5dda-b78a-d060d7ca015e
-- title:
--   T: flag Coeff Ideal Of Lattice fg and mem iff
-- statement:
--   The T construction uses the flag Coeff Ideal Of Lattice fg and mem iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/FlagCoeffIdealOfLatticeFgAndMemIffStatement.lean#L8-L9
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/FlagCoeffIdealOfLatticeFgAndMemIffStatement.lean#L8-L9

import Mathlib
import Definitions.hex_d1.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_FlagCoeffIdealOfLatticeFgAndMemIff
import Mathlib
import Definitions.hex_85.hex_34.Def_Formalism_SharpRestriction_CuspSpanNormBounds_IsPrimitiveSub
import Definitions.hex_a8.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_Ia
import Definitions.hex_6b.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_FlagCoeffIdealOfLatticeFgAndMemIffStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.flagCoeffIdealOfLattice_fg_and_mem_iff : ∀ {E : Type} [Field E] [NumberField E] [StarRing E] (S : Formalism.BasicNotions.HSpace E) (r : ℕ) (T : E) (F : Formalism.MainNotions.S.FlagG S r T) (Λ : Submodule (𝓞 E) S.V) (a : Fin r), Λ.FG → (GlobalTheory.RowLatXS.Ia Λ F a).FG ∧ ∀ t : E, t ∈ GlobalTheory.RowLatXS.Ia Λ F a ↔ ∃ x ∈ Λ, x ∈ F.Xa (a.val + 1) ∧ F.coefX x a = t := by sorry
