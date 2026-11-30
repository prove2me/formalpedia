-- Prove2me | Theorems.hex_4f.hex_ef.Thm_Formalism_CohomologicalDescent_HeightDescentMinors_hasSubst_pi0_alt
-- name    : Formalism.CohomologicalDescent.HeightDescentMinors.hasSubst_pi0_alt
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-11-22T19:18:51.128959+00:00
-- url     : https://prove2.me/theorems/4fef1753-41a7-4072-a5e0-456cf13cf653
-- title:
--   Height Descent Minors: has Subst pi0 alt
-- statement:
--   The Height Descent Minors construction uses the has Subst pi0 alt property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PieriBlockIdeals/PieriColumnMinors/HeightDescentMinors.lean#L1008-L1011
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PieriBlockIdeals/PieriColumnMinors/HeightDescentMinors.lean#L1008-L1011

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

theorem Formalism.CohomologicalDescent.HeightDescentMinors.hasSubst_pi0_alt : HasSubst (pi0 l O) := by sorry
