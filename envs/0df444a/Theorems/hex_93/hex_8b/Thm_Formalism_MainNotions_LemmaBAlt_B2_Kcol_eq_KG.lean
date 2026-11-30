-- Prove2me | Theorems.hex_93.hex_8b.Thm_Formalism_MainNotions_LemmaBAlt_B2_Kcol_eq_KG
-- name    : Formalism.MainNotions.LemmaBAlt.B2.Kcol_eq_KG
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T06:44:26.745216+00:00
-- url     : https://prove2.me/theorems/938b8c3c-645e-4ba4-beb0-c26a2d6df2cd
-- title:
--   B2: Kcol eq KG
-- statement:
--   The B2 construction uses the Kcol eq KG property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/FrobeniusPaths/EqEmptyIffSplit.lean#L754-L764
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/FrobeniusPaths/EqEmptyIffSplit.lean#L754-L764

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
variable (R : Type*) [CommRing R] {N : ℕ}

theorem Formalism.MainNotions.LemmaBAlt.B2.Kcol_eq_KG {n : ℕ} (mu : Fin (N + 1) → Fin n → ℤ) (c : ℤ) :
    ∀ j, j ≤ N → Kcol R mu c j = KG c (hsOf mu c) (xOf R N n) j
  := by sorry
