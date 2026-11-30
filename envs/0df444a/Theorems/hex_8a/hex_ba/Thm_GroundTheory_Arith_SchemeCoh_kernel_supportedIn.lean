-- Prove2me | Theorems.hex_8a.hex_ba.Thm_GroundTheory_Arith_SchemeCoh_kernel_supportedIn
-- name    : GroundTheory.Arith.SchemeCoh.kernel_supportedIn
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T08:02:19.795692+00:00
-- url     : https://prove2.me/theorems/8aba2e4f-d684-49c2-bea1-5efac5c88cf9
-- title:
--   Scheme Coh: kernel supported In
-- statement:
--   The Scheme Coh construction uses the kernel supported In property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ArithmeticGeometry/SchemeCohomology/ProperCohomology/Support.lean#L60-L70
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ArithmeticGeometry/SchemeCohomology/ProperCohomology/Support.lean#L60-L70

import Mathlib
import Definitions.hex_99.hex_94.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProjectiveCohomology_QcohLocal
import Definitions.hex_6d.hex_b2.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProperCohomology_Support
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
universe u
noncomputable section
variable {X : Scheme.{u}}
variable {F G : X.Modules} (φ : F ⟶ G) (W : X.Opens)

theorem GroundTheory.Arith.SchemeCoh.kernel_supportedIn (h : ∀ U : X.Opens, U ≤ W → Function.Bijective (φ.app U)) :
    Scheme.Modules.SupportedIn (kernel φ) (W : Set X)ᶜ := by sorry
