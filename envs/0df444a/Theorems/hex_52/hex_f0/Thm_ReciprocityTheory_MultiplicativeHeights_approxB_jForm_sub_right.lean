-- Prove2me | Theorems.hex_52.hex_f0.Thm_ReciprocityTheory_MultiplicativeHeights_approxB_jForm_sub_right
-- name    : ReciprocityTheory.MultiplicativeHeights.approxB_jForm_sub_right
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-25T14:28:17.252217+00:00
-- url     : https://prove2.me/theorems/52f06012-66bb-42d3-93f8-419ae2b47c68
-- title:
--   Multiplicative Heights: approx B j Form sub right
-- statement:
--   The Multiplicative Heights construction uses the approx B j Form sub right property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/SemistableReduction/ApproxBasisA.lean#L19-L21
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/SemistableReduction/ApproxBasisA.lean#L19-L21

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

theorem ReciprocityTheory.MultiplicativeHeights.approxB_jForm_sub_right (p : ℕ) {r : ℕ} (x y z : Fin r → ℂ) :
    jForm p x (y - z) = jForm p x y - jForm p x z := by sorry
