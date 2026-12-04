-- Prove2me | Theorems.hex_4f.hex_64.Thm_GlobalTheory_Discrepancy_isLogCanonicalMultiple_canonical
-- name    : GlobalTheory.Discrepancy.isLogCanonicalMultiple_canonical
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T09:22:33.094664+00:00
-- url     : https://prove2.me/theorems/4f64e5b0-b008-5708-b0a2-02b696ebc71e
-- title:
--   Discrepancy: is Log Canonical Multiple canonical
-- statement:
--   The Discrepancy construction uses the is Log Canonical Multiple canonical property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/Divisors₂/IsLogCanonicalMultipleCanonical.lean#L483-L506
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/Divisors₂/IsLogCanonicalMultipleCanonical.lean#L483-L506

import Mathlib
import Definitions.hex_31.hex_9b.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsIsClosedImmersionGenericPoint
import Definitions.hex_12.hex_eb.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_FinrankRiemannRochNsmulHyperplane
import Definitions.hex_9b.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_IsGloballyGeneratedIffGeneratingSections
import Definitions.hex_1d.hex_13.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_MemRangeOfForallHeightEqOneOfIsReflexive
import Definitions.hex_9d.hex_42.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_ExistsBasisKaehlerOfAlgebraicIndependent
import Definitions.hex_07.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SpanFinrankMaximalIdealLeNcardOfLeSupSq
import Definitions.hex_33.hex_af.Def_Development_AbelianVarietyTheory_Definitions_ShimuraVarieties_IsOpenOfMemIrreducibleComponentsOfFinite
import Definitions.hex_b8.hex_ba.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__IsLogCanonicalMultipleCanonical_ba147a4b1805030e
import Theorems.hex_e9.hex_d1.Thm_P2M_GlobalTheory_flat_spanBaseChange_inf_subspace__a8d93c9fa254
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_e4.hex_fe.Thm_P2M_GlobalTheory_normal_domain_height_one__5612c3bf64ed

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
open CategoryTheory AlgebraicGeometry TopologicalSpace
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open ReciprocityTheory.ChartRestriction.G.DVR.FlatBC (algX)
open GlobalTheory.Cartier GlobalTheory.TopForm GlobalTheory.QCoh
open GlobalTheory GlobalTheory.Discrepancy
variable {k : Type} [Field k] {X : Scheme.{0}} [IsIntegral X]
attribute [instance] DivOver.dvr
variable (p : X ⟶ Sp k) {n : ℕ}
variable {p} {Δ : X → ℚ} {η η' : RatForms p n} {x z : X} {m m' : ℕ} {g g' : X.functionFieldˣ}
  {E : DivOver p}
variable [PerfectField k] [LocallyOfFiniteType p]
omit [LocallyOfFiniteType p]

theorem GlobalTheory.Discrepancy.isLogCanonicalMultiple_canonical [IsLocallyNoetherian X] [SmoothOfRelativeDimension n p]
    (hn : topologicalKrullDim X = n) (D : CartierDiv X) (hm : 0 < m) :
    IsLogCanonicalMultiple p n (qWeil D m) m (m • canonical p n + D) := by sorry
