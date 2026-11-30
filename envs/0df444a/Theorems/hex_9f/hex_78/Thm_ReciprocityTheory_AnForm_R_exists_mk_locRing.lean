-- Prove2me | Theorems.hex_9f.hex_78.Thm_ReciprocityTheory_AnForm_R_exists_mk_locRing
-- name    : ReciprocityTheory.AnForm.R.exists_mk_locRing
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-25T12:38:46.886711+00:00
-- url     : https://prove2.me/theorems/9f78e029-d586-5fe2-b6cb-7db39e67b1de
-- title:
--   R: exists mk loc Ring
-- statement:
--   The R construction uses the exists mk loc Ring property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/AnalyticForms/RegularLocalRings/StalkLoc.lean#L249-L265
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/AnalyticForms/RegularLocalRings/StalkLoc.lean#L249-L265

import Mathlib
import Definitions.hex_1b.hex_fa.Def_ReciprocityTheory_AnalyticForms_RegularLocalRings_JacChart
import Definitions.hex_7b.hex_04.Def_ReciprocityTheory_AnalyticForms_RegularLocalRings_FinalTheorems
import Definitions.hex_d1.hex_1f.Def_ReciprocityTheory_AnalyticForms_RegularLocalRings_StalkLocA
import Definitions.hex_21.hex_6e.Def_ReciprocityTheory_AnalyticForms_RegularLocalRings_StalkLocB
import Definitions.hex_6e.hex_2a.Def_ReciprocityTheory_AnalyticForms_RegularLocalRings_StalkLoc
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory MvPolynomial
open ReciprocityTheory ReciprocityTheory.AnForm ReciprocityTheory.AnForm.R
noncomputable section
variable {W : Scheme.{0}} {s : W ⟶ Spec (.of ℂ)}

theorem ReciprocityTheory.AnForm.R.exists_mk_locRing {n : ℕ} (K : Ideal (MvPolynomial (Fin n) ℂ)) (p : Fin n → ℂ)
    (t : locRing K p) : ∃ a b : MvPolynomial (Fin n) ℂ, eval p b ≠ 0 ∧
      t * algebraMap _ (locRing K p) b = algebraMap _ (locRing K p) a := by sorry
