-- Prove2me | Theorems.hex_92.hex_d5.Thm_GlobalTheory_JumpWin_exists_finset_JW
-- name    : GlobalTheory.JumpWin.exists_finset_JW
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T00:14:57.811638+00:00
-- url     : https://prove2.me/theorems/92d5d5b6-8f21-58ba-b851-aaab379feb79
-- title:
--   Jump Win: exists finset JW
-- statement:
--   The Jump Win construction uses the exists finset JW property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/DecompositionLocalAbove.lean#L30-L57
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/DecompositionLocalAbove.lean#L30-L57

import Mathlib
import Definitions.hex_c6.hex_e2.Def_Formalism_SharpRestriction_LevelLetterCocycles_AdmissibleParameterJ
import Definitions.hex_5a.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DecompositionLocalAbove
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions Formalism.MainNotions.N Formalism.WeaklyAdmissibleFiltrations Module
noncomputable section
open GlobalTheory GlobalTheory.JumpWin
variable {D : D7}
open AdmissibleParameterJ

theorem GlobalTheory.JumpWin.exists_finset_JW (up : Bool) (j : ℕ) (ρ : D.what₂.Tau) :
    ∃ F : Finset ℚ, F.card ≤ D.R.r ∧ ∀ q ∈ JW D up j ρ, q ∈ F := by sorry
