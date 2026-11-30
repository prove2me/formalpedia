-- Prove2me | Theorems.hex_99.hex_f7.Thm_ReciprocityTheory_Aut_SplitPlace_card_quot
-- name    : ReciprocityTheory.Aut.SplitPlace.card_quot
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-25T14:02:54.434566+00:00
-- url     : https://prove2.me/theorems/99f77fa7-1609-5d9b-952b-77e759b6d927
-- title:
--   Split Place: card quot
-- statement:
--   The Split Place construction uses the card quot property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/Automorphisms/SplitCoeAlgebraMap.lean#L95-L113
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/Automorphisms/SplitCoeAlgebraMap.lean#L95-L113

import Definitions.hex_8f.hex_94.Def_ReciprocityTheory_Automorphisms_Unitary
import Definitions.hex_0a.hex_fb.Def_ReciprocityTheory_Automorphisms_PlaceA
import Definitions.hex_2c.hex_5a.Def_ReciprocityTheory_Automorphisms_SplitCoeAlgebraMap
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open ReciprocityTheory ReciprocityTheory.Aut
open NumberField IsDedekindDomain
variable {L : Type*} [Field L] [NumberField L] [IsCMField L]
local notation3 "L⁺" => maximalRealSubfield L

theorem ReciprocityTheory.Aut.SplitPlace.card_quot (s : SplitPlace L) :
    Nat.card (𝓞 L ⧸ s.w.asIdeal) = Nat.card (𝓞 L⁺ ⧸ s.v.asIdeal) := by sorry
