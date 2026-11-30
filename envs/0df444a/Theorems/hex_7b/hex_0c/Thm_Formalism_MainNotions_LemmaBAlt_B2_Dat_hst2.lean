-- Prove2me | Theorems.hex_7b.hex_0c.Thm_Formalism_MainNotions_LemmaBAlt_B2_Dat_hst2
-- name    : Formalism.MainNotions.LemmaBAlt.B2.Dat.hst2
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T09:39:30.045051+00:00
-- url     : https://prove2.me/theorems/7b0ca4d0-ec8e-4f67-aba7-c89577422e49
-- title:
--   Dat: hst2
-- statement:
--   The Dat construction uses the hst2 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/FrobeniusPaths/EqEmptyIffSplit.lean#L401-L403
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/FrobeniusPaths/EqEmptyIffSplit.lean#L401-L403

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
open Formalism.MainNotions.LemmaBAlt.B2.Dat
variable {N : ℕ} (d : Dat N r K σ R wv) (c : ℤ)

theorem Formalism.MainNotions.LemmaBAlt.B2.Dat.hst2 (j : ℕ) : d.hs (j + 1) ≤ d.hs j + 1 ∧ d.hs j ≤ d.hs (j + 1) + 1 := by sorry
