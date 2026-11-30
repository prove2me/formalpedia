-- Prove2me | Theorems.hex_9d.hex_cc.Thm_Formalism_MainNotions_LemmaBAlt_B2_sum_split
-- name    : Formalism.MainNotions.LemmaBAlt.B2.sum_split
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T06:42:02.763021+00:00
-- url     : https://prove2.me/theorems/9dcc09ca-1a87-4fc1-8d02-8b4784aea58a
-- title:
--   B2: sum split
-- statement:
--   The B2 construction uses the sum split property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/FrobeniusPaths/EqEmptyIffSplit.lean#L27-L30
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/FrobeniusPaths/EqEmptyIffSplit.lean#L27-L30

import Definitions.hex_7e.hex_61.Def_Formalism_SharpRestriction_GrowthBounds_StatementOfDegreeAndBound
import Definitions.hex_3a.hex_22.Def_Lemmata_GeneralBFactLeftFurther_Imports
import Definitions.hex_b5.hex_06.Def_Formalism_SharpRestriction_GrowthBounds_FrobeniusPaths_EqEmptyIffSplit
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Finset Formalism.MainNotions.G Formalism.MainNotions.CovariantDegrees
open Formalism Formalism.MainNotions Formalism.MainNotions.LemmaBAlt
open Formalism.MainNotions.LemmaBAlt.B2
variable {r K : ℕ}

theorem Formalism.MainNotions.LemmaBAlt.B2.sum_split {M : Type*} [AddCommMonoid M] (J : Finset (Fin (r + K))) (F : Fin (r + K) → M) :
    ∑ m ∈ J, F m = ∑ a ∈ Jp J, F (Fin.castAdd K a) + ∑ b ∈ Jt J, F (Fin.natAdd r b) := by sorry
