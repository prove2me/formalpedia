-- Prove2me | Theorems.hex_53.hex_ae.Thm_ModelDimension_Near_exists_spread
-- name    : ModelDimension.Near.exists_spread
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T01:52:24.243656+00:00
-- url     : https://prove2.me/theorems/53ae873b-8dc1-4067-8bec-53bae688030c
-- title:
--   Near: exists spread
-- statement:
--   The Near construction uses the exists spread property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/CommonZeroEvaluation/DualMapRComp.lean#L25-L52
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/CommonZeroEvaluation/DualMapRComp.lean#L25-L52

import Mathlib
import Definitions.hex_00.hex_70.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_OneArc
import Definitions.hex_86.hex_31.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_EigLatBasis
import Definitions.hex_61.hex_29.Def_Development_WeilBound_CoreStatements_CommonZeroEvaluation_DualMapRComp
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open ModelDimension ModelDimension.Near
open AlgebraicGeometry CategoryTheory
open ReciprocityTheory.ChartRestriction.G.Geo.Tor
open ReciprocityTheory.ChartRestriction.G.Chart (dualMapR)

theorem ModelDimension.Near.exists_spread {X : Scheme.{0}} {U : X.Opens} (hU : IsAffineOpen U) {S K : Type} [CommRing S] [Field K]
    (x : Sp S ⟶ X) (ψ : S →+* K) (f : Γ(X, U) →+* K) (hf : spMap ψ ≫ x = spMap f ≫ hU.fromSpec) :
    ∃ h : S, ψ h ≠ 0 ∧ ∃ fh : Γ(X, U) →+* Localization.Away h,
      spMap (algebraMap S (Localization.Away h)) ≫ x = spMap fh ≫ hU.fromSpec := by sorry
