-- Prove2me | Theorems.hex_5d.hex_34.Thm_GroundTheory_Arith_SchemeCoh_reesCoef_reesInc
-- name    : GroundTheory.Arith.SchemeCoh.reesCoef_reesInc
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T21:38:00.809245+00:00
-- url     : https://prove2.me/theorems/5d34c245-cee7-5e52-96c4-1f6315231c74
-- title:
--   Scheme Coh: rees Coef rees Inc
-- statement:
--   The Scheme Coh construction uses the rees Coef rees Inc property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ArithmeticGeometry/SchemeCohomology/ProperCohomology/FormalDegree.lean#L132-L135
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ArithmeticGeometry/SchemeCohomology/ProperCohomology/FormalDegree.lean#L132-L135

import Mathlib
import Definitions.hex_48.hex_10.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProperCohomology_ReesNatural
import Definitions.hex_4b.hex_70.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProperCohomology_FormalIdealMul
import Definitions.hex_39.hex_e4.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProperCohomology_CechFamily
import Definitions.hex_d3.hex_6e.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProperCohomology_FormalDegree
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
variable {A : Type u} [CommRing A] [IsNoetherianRing A] (I : Ideal A) {X : Scheme.{u}}
  [X.Over (Spec (.of A))] {F : X.Modules}
variable [F.IsQuasicoherent]
variable (hF : IsCoherent F)
variable {V : X.Opens} (hV : IsAffineOpen V)

theorem GroundTheory.Arith.SchemeCoh.reesCoef_reesInc (n k : ℕ) (g : Γ(idealPow I F n, V)) :
    reesCoef I hF hV k (reesInc I hF hV n g) = if n = k then (idealPowι I F n).app V g else 0 := by sorry
