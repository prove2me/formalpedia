-- Prove2me | Theorems.hex_56.hex_d7.Thm_ReciprocityTheory_ChartRestriction_DS_Mult1_schurDichotomy
-- name    : ReciprocityTheory.ChartRestriction.DS.Mult1.schurDichotomy
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T16:02:44.765544+00:00
-- url     : https://prove2.me/theorems/56d7d13e-3c53-5def-b61e-9fe4e4cb69c9
-- title:
--   Mult1: schur Dichotomy
-- statement:
--   The Mult1 construction uses the schur Dichotomy property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/MultiplicityOne/JDicho.lean#L13-L105
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/MultiplicityOne/JDicho.lean#L13-L105

import Definitions.hex_24.hex_66.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_TransposeUnitary
import Definitions.hex_6d.hex_c3.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_JDichoA
import Definitions.hex_4e.hex_fb.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_JDicho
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
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.Mult1
open ConjugateHilbertSpace

theorem ReciprocityTheory.ChartRestriction.DS.Mult1.schurDichotomy : SchurDichotomy := by sorry
