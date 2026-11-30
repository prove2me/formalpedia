-- Prove2me | Theorems.hex_c0.hex_84.Thm_GlobalTheory_SecRingIso_hom_ext_affine
-- name    : GlobalTheory.SecRingIso.hom_ext_affine
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T10:23:23.623857+00:00
-- url     : https://prove2.me/theorems/c0849bc6-71ea-4a8e-a775-4528ae0188ae
-- title:
--   Sec Ring Iso: hom ext affine
-- statement:
--   The Sec Ring Iso construction uses the hom ext affine property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/UniformizationProofs/ExistsIsoOfSectionRingEquiv.lean#L47-L55
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/UniformizationProofs/ExistsIsoOfSectionRingEquiv.lean#L47-L55

import Mathlib
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_c7.hex_08.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ValCalc
import Definitions.hex_fe.hex_3c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_FamMod
import Definitions.hex_f6.hex_08.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_SecExtendOfNonzeroLocus
import Definitions.hex_aa.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsIsoOfSectionRingEquiv
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory
open GlobalTheory.SecRingIso
open ReciprocityTheory.ChartRestriction.G.Geo.Tor LBGerm TopologicalSpace
variable {X X' Y Z : Scheme.{0}}

theorem GlobalTheory.SecRingIso.hom_ext_affine {U : X.Opens} (hU : IsAffineOpen U) {φ ψ : Z ⟶ X} (hφ : ∀ z, φ z ∈ U) (hψ : ∀ z, ψ z ∈ U)
    (h : ∀ (f : Γ(X, U)) (z : Z), gs φ z U f = gs ψ z U f) : φ = ψ := by sorry
