-- Prove2me | Theorems.hex_d8.hex_4f.Thm_Formalism_MainNotions_LemmaBAlt_B2_ar2
-- name    : Formalism.MainNotions.LemmaBAlt.B2.ar2
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T12:51:54.989434+00:00
-- url     : https://prove2.me/theorems/d84f0a76-0e14-507e-8941-677d890971fc
-- title:
--   B2: ar2
-- statement:
--   The B2 construction uses the ar2 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/FrobeniusPaths/EqEmptyIffSplit.lean#L366-L369
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/FrobeniusPaths/EqEmptyIffSplit.lean#L366-L369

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
variable {σ : Type*} {R : Type*} [CommRing R] {wv : σ → ℕ} {r K : ℕ}

theorem Formalism.MainNotions.LemmaBAlt.B2.ar2 {d d' w om : ℕ} (h : d' + 1 ≤ d) (hw : w ≤ om) : om + d' * w ≤ d * (om + 1) := by sorry
