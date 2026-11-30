-- Prove2me | Theorems.hex_b4.hex_31.Thm_ReciprocityTheory_MultiplicativeHeights_DegAdd_fin_append_comp_equiv
-- name    : ReciprocityTheory.MultiplicativeHeights.DegAdd.fin_append_comp_equiv
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-25T11:01:38.514076+00:00
-- url     : https://prove2.me/theorems/b4314b58-01e7-4e35-9175-0dc76006e1b6
-- title:
--   Deg Add: fin append comp equiv
-- statement:
--   The Deg Add construction uses the fin append comp equiv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/SemistableReduction/ExistsIntSmulMemSpan.lean#L61-L64
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/SemistableReduction/ExistsIntSmulMemSpan.lean#L61-L64

import Definitions.hex_33.hex_a9.Def_ReciprocityTheory_SemistableReduction_LatSemiSt
import Definitions.hex_a4.hex_3f.Def_Lemmata_GeneralBFactBisAlt_Imports
import Definitions.hex_5c.hex_40.Def_ReciprocityTheory_SemistableReduction_ExistsIntSmulMemSpan
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open ReciprocityTheory ReciprocityTheory.MultiplicativeHeights
open ReciprocityTheory.MultiplicativeHeights.DegAdd
open NumberField

theorem ReciprocityTheory.MultiplicativeHeights.DegAdd.fin_append_comp_equiv {α : Type} {k m : ℕ} (b : Fin k → α) (c : Fin m → α) :
    Fin.append b c ∘ finSumFinEquiv = Sum.elim b c := by sorry
