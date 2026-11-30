-- Prove2me | Theorems.hex_89.hex_40.Thm_GroundTheory_Arith_SchemeCoh_Scheme_Modules_SupportedIn_isZero_restrict
-- name    : GroundTheory.Arith.SchemeCoh.Scheme.Modules.SupportedIn.isZero_restrict
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T09:10:02.492767+00:00
-- url     : https://prove2.me/theorems/89407e25-91cb-5c02-a093-0f4131ee129c
-- title:
--   Supported In: is Zero restrict
-- statement:
--   The Supported In construction uses the is Zero restrict property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ArithmeticGeometry/SchemeCohomology/ProperCohomology/SupportMore.lean#L75-L80
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ArithmeticGeometry/SchemeCohomology/ProperCohomology/SupportMore.lean#L75-L80

import Mathlib
import Definitions.hex_6d.hex_b2.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProperCohomology_Support
import Definitions.hex_d7.hex_a6.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProperCohomology_CohFinite
import Definitions.hex_e1.hex_65.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProperCohomology_SupportMore
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Arith GroundTheory.Arith.SchemeCoh
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace Limits
open scoped ZeroObject
universe w' u
noncomputable section
variable {X : Scheme.{u}}
open GroundTheory.Arith.SchemeCoh.Scheme GroundTheory.Arith.SchemeCoh.Scheme.Modules GroundTheory.Arith.SchemeCoh.Scheme.Modules.SupportedIn

theorem GroundTheory.Arith.SchemeCoh.Scheme.Modules.SupportedIn.isZero_restrict {F : X.Modules} {T : Set X} (h : Scheme.Modules.SupportedIn F T)
    (U : X.Opens) (hU : Disjoint (U : Set X) T) :
    IsZero ((Scheme.Modules.restrictFunctor U.ι).obj F) := by sorry
