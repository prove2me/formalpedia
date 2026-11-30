-- Prove2me | Theorems.hex_c6.hex_43.Thm_ReciprocityTheory_MultiplicativeHeights_DegAdd_index_split
-- name    : ReciprocityTheory.MultiplicativeHeights.DegAdd.index_split
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-25T11:01:44.496876+00:00
-- url     : https://prove2.me/theorems/c6438f59-209b-41d4-8220-36ab1f6e78dc
-- title:
--   Deg Add: index split
-- statement:
--   The Deg Add construction uses the index split property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/SemistableReduction/ExistsIntSmulMemSpan.lean#L75-L125
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/SemistableReduction/ExistsIntSmulMemSpan.lean#L75-L125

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

theorem ReciprocityTheory.MultiplicativeHeights.DegAdd.index_split {K : Type} [Field K] [NumberField K] {r k m : ℕ}
    (L : Submodule (𝓞 K) (Fin r → K)) (b : Fin k → Fin r → K) (c : Fin m → Fin r → K)
    (hb : ∀ i, b i ∈ L) (hc : ∀ j, c j ∈ L)
    (hdis : Disjoint (Submodule.span K (Set.range b)) (Submodule.span K (Set.range c))) :
    (Submodule.span (𝓞 K) (Set.range (Fin.append b c))).toAddSubgroup.relIndex L.toAddSubgroup =
      (Submodule.span (𝓞 K) (Set.range b)).toAddSubgroup.relIndex (satSub L b).toAddSubgroup *
      (satSub L b ⊔ Submodule.span (𝓞 K) (Set.range c)).toAddSubgroup.relIndex
        L.toAddSubgroup := by sorry
