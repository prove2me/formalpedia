-- Prove2me | Theorems.hex_ce.hex_dd.Thm_GlobalTheory_LB_exists_isGen_iff_nonempty_iso
-- name    : GlobalTheory.LB.exists_isGen_iff_nonempty_iso
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T10:42:30.825994+00:00
-- url     : https://prove2.me/theorems/cedd3462-cef0-457d-a0f2-5d23cb8bdb23
-- title:
--   LB: exists is Gen iff nonempty iso
-- statement:
--   The LB construction uses the exists is Gen iff nonempty iso property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CoherentCohomologyProofs/ExistsIsGenOfUniqueFactorizationMonoid.lean#L448-L458
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CoherentCohomologyProofs/ExistsIsGenOfUniqueFactorizationMonoid.lean#L448-L458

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
variable {L M : LB X}

theorem GlobalTheory.LB.exists_isGen_iff_nonempty_iso (hL : L.IsLB) :
    (∃ t : LB.Gen L, t.IsGen) ↔ Nonempty (unitMod X ≅ toMod L) := by sorry
