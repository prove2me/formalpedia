-- Prove2me | Theorems.hex_a7.hex_f3.Thm_ReciprocityTheory_AnForm_R_AlgRes_isOpen_nonvan
-- name    : ReciprocityTheory.AnForm.R.AlgRes.isOpen_nonvan
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-11-24T06:06:05.149804+00:00
-- url     : https://prove2.me/theorems/a7f3a901-6fb1-4585-82f9-daf53c78b8c1
-- title:
--   Alg Res: is Open nonvan
-- statement:
--   The Alg Res construction uses the is Open nonvan property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/AnalyticForms/RegularLocalRings/SNCstep.lean#L116-L125
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/AnalyticForms/RegularLocalRings/SNCstep.lean#L116-L125

import Definitions.hex_2d.hex_38.Def_ReciprocityTheory_AnalyticForms_RegularLocalRings_ExistsAtlas
import Definitions.hex_f1.hex_0f.Def_ReciprocityTheory_AnalyticForms_RegularLocalRings_SNCstep
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.AnForm ReciprocityTheory.AnForm.R
open MvPolynomial ReciprocityTheory.AnForm.M
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]

theorem ReciprocityTheory.AnForm.R.AlgRes.isOpen_nonvan {P D : Ideal (MvPolynomial (Σ k, ι k) ℂ)} {e : ℕ}
    (R : AlgRes ι P D e) (i : Fin R.n) (g : MvPolynomial (Fin (R.amb i)) ℂ) :
    IsOpen {y | y ∈ R.src i ∧ eval (R.coord i y) g ≠ 0} := by sorry
