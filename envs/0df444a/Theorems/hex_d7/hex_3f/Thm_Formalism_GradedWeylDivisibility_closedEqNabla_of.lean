-- Prove2me | Theorems.hex_d7.hex_3f.Thm_Formalism_GradedWeylDivisibility_closedEqNabla_of
-- name    : Formalism.GradedWeylDivisibility.closedEqNabla_of
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-11-23T22:54:03.278983+00:00
-- url     : https://prove2.me/theorems/d73f049c-d71b-4baa-860d-b2740fd65186
-- title:
--   Graded Weyl Divisibility: closed Eq Nabla of
-- statement:
--   The Graded Weyl Divisibility construction uses the closed Eq Nabla of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/GradedWeylDivisibility/FockSpaceTableaux/ClosedEqNabla.lean#L55-L113
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/GradedWeylDivisibility/FockSpaceTableaux/ClosedEqNabla.lean#L55-L113

import Definitions.hex_af.hex_81.Def_Formalism_GradedWeylDivisibility_StatementB
import Definitions.hex_c3.hex_5a.Def_Formalism_GradedWeylDivisibility_DualWeylDominanceOf
import Definitions.hex_4b.hex_e3.Def_Formalism_GradedWeylDivisibility_FockSpaceTableaux_LClosedeqLemmas
import Definitions.hex_2c.hex_89.Def_Formalism_GradedWeylDivisibility_FockSpaceTableaux_ClosedEqNabla
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial
noncomputable section
open Formalism Formalism.GradedWeylDivisibility

theorem Formalism.GradedWeylDivisibility.closedEqNabla_of (h1 : HWInClosed) (h2 : FockQPos) (h3 : FockQBilin) (h4 : FockQRowDivAdj) :
    ClosedEqNabla := by sorry
