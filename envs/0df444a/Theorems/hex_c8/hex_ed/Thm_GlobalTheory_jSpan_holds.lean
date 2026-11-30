-- Prove2me | Theorems.hex_c8.hex_ed.Thm_GlobalTheory_jSpan_holds
-- name    : GlobalTheory.jSpan_holds
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T12:29:36.566666+00:00
-- url     : https://prove2.me/theorems/c8eddda7-c782-4672-99ea-722ac63cccfa
-- title:
--   Global Theory: j Span holds
-- statement:
--   The Global Theory construction uses the j Span holds property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/SpanOfLocalCohomologyShape.lean#L95-L102
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/SpanOfLocalCohomologyShape.lean#L95-L102

import Mathlib
import Definitions.hex_09.hex_e1.Def_Formalism_WachLatticeTwists_LatticeDualFibres_FibreDualStable
import Definitions.hex_11.hex_81.Def_Formalism_GaloisCohomology_StatementLoc
import Definitions.hex_ed.hex_ca.Def_ReciprocityTheory_ReductiveGroups_TraceFormulas_LatDefs
import Definitions.hex_46.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SpanOfLocalCohomologyShape
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory.Gal Formalism.RepresentationBoundsCohomology.LOC
open GlobalTheory
open ReciprocityTheory.Gal Formalism.RepresentationBoundsCohomology.LOC

theorem GlobalTheory.jSpan_holds : ReciprocityTheory.ChartRestriction.T2.JSpan := by sorry
