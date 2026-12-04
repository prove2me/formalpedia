-- Prove2me | Theorems.hex_62.hex_66.Thm_GroundTheory_Automorphic_UnitaryAdmissible_Ad_centralZ
-- name    : GroundTheory.Automorphic.UnitaryAdmissible.Ad_centralZ
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T09:30:46.14993+00:00
-- url     : https://prove2.me/theorems/6266b54f-7364-5c82-ae8a-9da2baace92b
-- title:
--   Unitary Admissible: Ad central Z
-- statement:
--   The Unitary Admissible construction uses the Ad central Z property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/UnitaryAdmissible/CuspCentral.lean#L82-L88
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/UnitaryAdmissible/CuspCentral.lean#L82-L88

import Mathlib
import Definitions.hex_70.hex_2a.Def_GroundTheory_AutomorphicForms_CuspidalDiscreteness_SummandsAreCuspForms
import Definitions.hex_2e.hex_b6.Def_GroundTheory_AutomorphicForms_DixmierMalliavinBasic
import Definitions.hex_7b.hex_9a.Def_GroundTheory_AutomorphicForms_UnitaryAdmissible_CuspCentral
import Theorems.hex_79.hex_9c.Thm_GroundTheory_Automorphic_AutomorphicForm_isExpLieAlgebra

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GroundTheory GroundTheory.Automorphic
open GroundTheory.Automorphic.UnitaryAdmissible
open NumberField NumberField.InfinitePlace AutomorphicForm CuspidalSpectrum Reduction
open scoped NumberField.AdeleRing
attribute [local instance 100] LieRing.ofAssociativeRing
variable {K : Type*} [Field K] [NumberField K] {n : ℕ}

theorem GroundTheory.Automorphic.UnitaryAdmissible.Ad_centralZ (g : archGroup K n) :
    (isExpLieAlgebra K n).Ad g ((isExpLieAlgebra K n).ofLie (centralZ K n)) =
      (isExpLieAlgebra K n).ofLie (centralZ K n) := by sorry
