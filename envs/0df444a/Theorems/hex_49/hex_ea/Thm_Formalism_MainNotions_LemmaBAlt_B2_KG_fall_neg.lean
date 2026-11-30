-- Prove2me | Theorems.hex_49.hex_ea.Thm_Formalism_MainNotions_LemmaBAlt_B2_KG_fall_neg
-- name    : Formalism.MainNotions.LemmaBAlt.B2.KG_fall_neg
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T20:14:08.051794+00:00
-- url     : https://prove2.me/theorems/49eaf77b-d9aa-54a4-b65a-ee80d2187c50
-- title:
--   B2: KG fall neg
-- statement:
--   The B2 construction uses the KG fall neg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/FrobeniusPaths/EqEmptyIffSplit.lean#L193-L195
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/FrobeniusPaths/EqEmptyIffSplit.lean#L193-L195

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
variable {n : ℕ} {P : Type*} [CommRing P] {c : ℤ} {hs : ℕ → ℕ} {x : ℕ → Fin n → P} {j : ℕ}

theorem Formalism.MainNotions.LemmaBAlt.B2.KG_fall_neg (hc : ¬ 1 ≤ c) (h : hs (j + 1) < hs j) : KG c hs x (j + 1) = wedgeR (x j) (KG c hs x j) := by sorry
