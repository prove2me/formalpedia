-- Prove2me | Theorems.hex_5c.hex_51.Thm_ReciprocityTheory_MultiplicativeHeights_approxB_card_pos
-- name    : ReciprocityTheory.MultiplicativeHeights.approxB_card_pos
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-11-23T10:17:43.041798+00:00
-- url     : https://prove2.me/theorems/5c51bac5-616d-45a0-b46d-4bde001b49ca
-- title:
--   Multiplicative Heights: approx B card pos
-- statement:
--   The Multiplicative Heights construction uses the approx B card pos property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/SemistableReduction/ApproxBasisA.lean#L106-L112
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/SemistableReduction/ApproxBasisA.lean#L106-L112

import Definitions.hex_e1.hex_8a.Def_ReciprocityTheory_SemistableReduction_TorsionNonvanishStatement
import Definitions.hex_fc.hex_47.Def_ReciprocityTheory_SemistableReduction_ApproxBasisA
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
open Matrix NumberField ComplexConjugate
open scoped ComplexOrder

theorem ReciprocityTheory.MultiplicativeHeights.approxB_card_pos {r p : ℕ} (hp : p ≤ r) : Fintype.card (ApproxPosIdx r p) = p := by sorry
