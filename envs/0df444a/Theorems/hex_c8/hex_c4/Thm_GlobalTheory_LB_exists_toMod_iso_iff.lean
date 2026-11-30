-- Prove2me | Theorems.hex_c8.hex_c4.Thm_GlobalTheory_LB_exists_toMod_iso_iff
-- name    : GlobalTheory.LB.exists_toMod_iso_iff
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T01:19:47.273822+00:00
-- url     : https://prove2.me/theorems/c8c4fe16-32f9-449f-841a-434da9edddca
-- title:
--   LB: exists to Mod iso iff
-- statement:
--   The LB construction uses the exists to Mod iso iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CoherentCohomologyProofs/ExistsIsGenOfUniqueFactorizationMonoid.lean#L309-L314
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CoherentCohomologyProofs/ExistsIsGenOfUniqueFactorizationMonoid.lean#L309-L314

import Mathlib
import Definitions.hex_d7.hex_29.Def_Development_AbelianVarietyTheory_Definitions_QuasicoherentCohomology_BijectiveSmulChartSec
import Definitions.hex_b7.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_IsQuasicoherentOfForallExistsAffine
import Definitions.hex_0d.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_ExistsUnitSmulEqOfBijectiveToSpanSingleton
import Definitions.hex_30.hex_d3.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsCompletedStrictHens
import Definitions.hex_35.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_ExistsIsGenOfUniqueFactorizationMonoid
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry TopologicalSpace Opposite TensorProduct
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory
open GlobalTheory.LB
variable {X : Scheme.{0}}
variable {F : X.Modules} {ι : Type} {U : ι → X.Opens} {e : ∀ i, Γ(F, U i)}

theorem GlobalTheory.LB.exists_toMod_iso_iff (F : X.Modules) :
    (∃ L : LB X, L.IsLB ∧ Nonempty (toMod L ≅ F)) ↔
      ∀ x : X, ∃ (U : X.Opens) (_ : x ∈ U) (e : Γ(F, U)), IsFrame e := by sorry
