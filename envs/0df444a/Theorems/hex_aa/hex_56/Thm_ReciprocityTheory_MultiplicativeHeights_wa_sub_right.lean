-- Prove2me | Theorems.hex_aa.hex_56.Thm_ReciprocityTheory_MultiplicativeHeights_wa_sub_right
-- name    : ReciprocityTheory.MultiplicativeHeights.wa_sub_right
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-11-23T17:14:51.041665+00:00
-- url     : https://prove2.me/theorems/aa56b77a-63b4-4c7d-991f-a67ad50d8e65
-- title:
--   Multiplicative Heights: wa sub right
-- statement:
--   The Multiplicative Heights construction uses the wa sub right property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/SemistableReduction/SemiDegAA.lean#L28-L30
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/SemistableReduction/SemiDegAA.lean#L28-L30

import Definitions.hex_cb.hex_a3.Def_ReciprocityTheory_SemistableReduction_SemiDegSt
import Definitions.hex_53.hex_ed.Def_ReciprocityTheory_SemistableReduction_SemiDegAA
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
open Module

theorem ReciprocityTheory.MultiplicativeHeights.wa_sub_right {K : Type} [Field K] [NumberField K] {r : ℕ} (S : HermForm K r)
    (x y z : Fin r → K) : S.h x (y - z) = S.h x y - S.h x z := by sorry
