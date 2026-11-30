-- Prove2me | Theorems.hex_67.hex_83.Thm_ReciprocityTheory_AnForm_A_pmWt_comp_perm
-- name    : ReciprocityTheory.AnForm.A.pmWt_comp_perm
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-25T09:19:44.803876+00:00
-- url     : https://prove2.me/theorems/67834083-a524-57ca-adfe-c306624bb2d0
-- title:
--   A: pm Wt comp perm
-- statement:
--   The A construction uses the pm Wt comp perm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/AnalyticForms/PlurisubharmonicFunctions/MdiscPos.lean#L62-L69
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/AnalyticForms/PlurisubharmonicFunctions/MdiscPos.lean#L62-L69

import Definitions.hex_bd.hex_dd.Def_ReciprocityTheory_AnalyticForms_MaIntEmpty
import Definitions.hex_bf.hex_3c.Def_ReciprocityTheory_AnalyticForms_PlurisubharmonicFunctions_MdiscPos
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.AnForm ReciprocityTheory.AnForm.A
open Matrix Finset
open scoped ComplexOrder
variable {D : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem ReciprocityTheory.AnForm.A.pmWt_comp_perm (g : Fin D → Fin D × ι) (τ : Equiv.Perm (Fin D)) :
    pmWt (g ∘ τ) = pmWt g := by sorry
