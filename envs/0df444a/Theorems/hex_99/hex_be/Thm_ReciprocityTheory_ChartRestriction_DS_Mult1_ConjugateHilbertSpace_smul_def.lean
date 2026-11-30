-- Prove2me | Theorems.hex_99.hex_be.Thm_ReciprocityTheory_ChartRestriction_DS_Mult1_ConjugateHilbertSpace_smul_def
-- name    : ReciprocityTheory.ChartRestriction.DS.Mult1.ConjugateHilbertSpace.smul_def
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T15:49:44.006274+00:00
-- url     : https://prove2.me/theorems/99be154c-b88a-5794-9655-ed57daaf93ad
-- title:
--   Conjugate Hilbert Space: smul def
-- statement:
--   The Conjugate Hilbert Space construction uses the smul def property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/MultiplicityOne/JDichoA.lean#L23-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/MultiplicityOne/JDichoA.lean#L23-L23

import Mathlib
import Definitions.hex_2b.hex_a6.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BridgeCSchur
import Definitions.hex_6d.hex_c3.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_JDichoA
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory ComplexConjugate
open scoped InnerProductSpace
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.Mult1 ReciprocityTheory.ChartRestriction.DS.Mult1.ConjugateHilbertSpace
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

theorem ReciprocityTheory.ChartRestriction.DS.Mult1.ConjugateHilbertSpace.smul_def (c : ℂ) (x : Cj H) : c • x = toCj (conj c • ofCj x) := by sorry
