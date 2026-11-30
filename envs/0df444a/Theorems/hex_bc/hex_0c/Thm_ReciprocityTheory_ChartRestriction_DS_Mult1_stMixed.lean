-- Prove2me | Theorems.hex_bc.hex_0c.Thm_ReciprocityTheory_ChartRestriction_DS_Mult1_stMixed
-- name    : ReciprocityTheory.ChartRestriction.DS.Mult1.stMixed
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T05:58:34.110275+00:00
-- url     : https://prove2.me/theorems/bc0c2643-4c1f-56bb-9310-b6af2a795d34
-- title:
--   Mult1: st Mixed
-- statement:
--   The Mult1 construction uses the st Mixed property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/MultiplicityOne/JMixed.lean#L13-L145
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/MultiplicityOne/JMixed.lean#L13-L145

import Definitions.hex_b6.hex_b9.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_JMixedA
import Definitions.hex_46.hex_f2.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_JSchurG
import Definitions.hex_73.hex_6f.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_JMixed
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix MeasureTheory
open scoped ENNReal ComplexConjugate InnerProductSpace
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.Mult1
open Formalism.QuantumDeterminants Formalism.FourierDecayAlt.B Formalism.FourierDecayAlt.B2 ConjugateNormInequalities MixedNormBounds

theorem ReciprocityTheory.ChartRestriction.DS.Mult1.stMixed (h : UnitaryGroupStructuralFacts) : StMixed := by sorry
