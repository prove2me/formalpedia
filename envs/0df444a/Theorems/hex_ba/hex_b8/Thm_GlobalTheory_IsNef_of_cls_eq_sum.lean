-- Prove2me | Theorems.hex_ba.hex_b8.Thm_GlobalTheory_IsNef_of_cls_eq_sum
-- name    : GlobalTheory.IsNef.of_cls_eq_sum
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T06:16:17.272498+00:00
-- url     : https://prove2.me/theorems/bab87c5b-99fd-544b-9134-d2602c3a647d
-- title:
--   Is Nef: of cls eq sum
-- statement:
--   The Is Nef construction uses the of cls eq sum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/LineBundleGlobalSectionsDimCongrPicardClass.lean#L429-L438
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/LineBundleGlobalSectionsDimCongrPicardClass.lean#L429-L438

import Mathlib
import Definitions.hex_70.hex_ed.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_LocusEqTopOfDualPow
import Definitions.hex_1c.hex_85.Def_Development_AbelianVarietyTheory_Definitions_QuasicoherentCohomology_InterNumConsEqCokernel
import Definitions.hex_7b.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_IsIsoGrCechMapPolyToGamma
import Definitions.hex_b9.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_ExistsLinearMapMultilinearMapBaseChange
import Definitions.hex_82.hex_47.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_RingKrullDimQuotientEqOfMemMinimalPrimes
import Definitions.hex_fb.hex_07.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_GeometricallyReducedOfPerfectField
import Definitions.hex_9e.hex_46.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_CoeNonzeroLocusCanonicalEqComplRange
import Definitions.hex_fc.hex_40.Def_Development_AbelianVarietyTheory_Definitions_Divisors_LineBundleGlobalSectionsDimCongrPicardClass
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
open CategoryTheory AlgebraicGeometry TopologicalSpace Opposite Limits Filter
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open ReciprocityTheory.ChartRestriction.G.Out (nonzeroLocus)
open GlobalTheory.QCoh GlobalTheory.CechPic
open GlobalTheory
variable {k : Type} [Field k] {X Y : Scheme.{0}} [Algebra k Γ(X, ⊤)] {H L M N A B : LB X}

theorem GlobalTheory.IsNef.of_cls_eq_sum {ι : Type*} (s : Finset ι) {P : ι → LB X} (hP : ∀ i, IsNef k (P i))
    (n : ι → ℕ) (hH : IsAmpleLB H) (hN : N.IsLB)
    (e : cls N hN = ∑ i ∈ s, n i • cls (P i) (hP i).isLB) : IsNef k N := by sorry
