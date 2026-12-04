-- Prove2me | Theorems.hex_c3.hex_78.Thm_GlobalTheory_ProperCurve_exists_hom
-- name    : GlobalTheory.ProperCurve.exists_hom
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T09:25:15.914007+00:00
-- url     : https://prove2.me/theorems/c37859bb-4bb9-5917-b1ab-d1f7980e5478
-- title:
--   Proper Curve: exists hom
-- statement:
--   The Proper Curve construction uses the exists hom property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MemLocalSubringGenericPoint.lean#L354-L380
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MemLocalSubringGenericPoint.lean#L354-L380

import Mathlib
import Definitions.hex_d5.hex_cb.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsTorsionFreeOfForallExists
import Definitions.hex_ef.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_IsProjOverIffIsProperAndExistsIsAmpleLB
import Definitions.hex_13.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_ExistsLineBundleExtension
import Definitions.hex_82.hex_47.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_RingKrullDimQuotientEqOfMemMinimalPrimes
import Definitions.hex_9a.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemLocalSubringGenericPoint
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
open CategoryTheory AlgebraicGeometry TopologicalSpace Opposite Limits Polynomial
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.ProperCurve
open GlobalTheory.ExtendLineBundle GlobalTheory.ProjSpace
variable {C : Scheme.{0}} [IsIntegral C]
attribute [local instance] GlobalTheory.ProperCurve.specOrder

theorem GlobalTheory.ProperCurve.exists_hom {k : Type} [Field k] (f : C ⟶ Sp k) {n : ℕ} (t : Fin (n + 1) → C.functionField)
    (ht : ∀ i, t i ≠ 0) (H : ∀ x, ∃ i, ∀ j, t j / t i ∈ localSubring x) :
    ∃ φ : C ⟶ PSpace k n, φ ≫ PSpace.str k n = f ∧
      ∀ i x, φ x ∈ chart k n i ↔ ∀ j, t j / t i ∈ localSubring x := by sorry
