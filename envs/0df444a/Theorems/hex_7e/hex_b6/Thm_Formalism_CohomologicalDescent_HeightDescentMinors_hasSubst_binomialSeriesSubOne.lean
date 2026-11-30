-- Prove2me | Theorems.hex_7e.hex_b6.Thm_Formalism_CohomologicalDescent_HeightDescentMinors_hasSubst_binomialSeriesSubOne
-- name    : Formalism.CohomologicalDescent.HeightDescentMinors.hasSubst_binomialSeriesSubOne
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-11-23T10:31:52.533321+00:00
-- url     : https://prove2.me/theorems/7eb69fe6-07fa-4a16-a46e-8ecb58bcfef1
-- title:
--   Height Descent Minors: has Subst binomial Series Sub One
-- statement:
--   The Height Descent Minors construction uses the has Subst binomial Series Sub One property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PieriBlockIdeals/PieriColumnMinors/HeightDescentMinors.lean#L1002-L1002
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PieriBlockIdeals/PieriColumnMinors/HeightDescentMinors.lean#L1002-L1002

import Definitions.hex_f2.hex_32.Def_Formalism_PieriBlockIdeals_CapelliCentralEnveloping
import Definitions.hex_b0.hex_2f.Def_Formalism_PieriBlockIdeals_PieriColumnMinors_HeightDescentMinors
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset PowerSeries
open Formalism Formalism.CohomologicalDescent Formalism.CohomologicalDescent.HeightDescentMinors
variable (l : ℕ) [Fact l.Prime] (O : Type) [CommRing O] [Algebra ℤ_[l] O]

theorem Formalism.CohomologicalDescent.HeightDescentMinors.hasSubst_binomialSeriesSubOne (c : ℤ_[l]) : HasSubst (br l O c) := by sorry
