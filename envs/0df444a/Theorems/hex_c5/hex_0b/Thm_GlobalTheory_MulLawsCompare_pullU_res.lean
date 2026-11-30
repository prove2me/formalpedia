-- Prove2me | Theorems.hex_c5.hex_0b.Thm_GlobalTheory_MulLawsCompare_pullU_res
-- name    : GlobalTheory.MulLawsCompare.pullU_res
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T12:23:27.051807+00:00
-- url     : https://prove2.me/theorems/c50b7cc6-8c98-4f59-a2fa-064cf91cb1a0
-- title:
--   Mul Laws Compare: pull U res
-- statement:
--   The Mul Laws Compare construction uses the pull U res property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/AbelianSchemeLawProofs/NatCastNeZeroOfIsUnit.lean#L26-L31
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/AbelianSchemeLawProofs/NatCastNeZeroOfIsUnit.lean#L26-L31

import Mathlib
import Definitions.hex_78.hex_a1.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_GlobalSectionsRankAlgClosed
import Definitions.hex_c4.hex_98.Def_Development_AbelianVarietyTheory_BlockTheory_AbelianSchemeLaw_MultiplicationEtaleTorsion
import Definitions.hex_a0.hex_20.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_IsIsoIffBijectiveOverAlgClosed
import Definitions.hex_e7.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_NatCastNeZeroOfIsUnit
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
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj
  AlgebraicGeometry
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.MulLawsCompare
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out GlobalTheory.IndefiniteRowSideFullHecke.MultiplicationEtaleTorsion

theorem GlobalTheory.MulLawsCompare.pullU_res {X Y : Scheme.{0}} (f : Y ⟶ X) {U V : X.Opens} (h : U ≤ V) (u : Γ(X, V)ˣ) :
    pullU f U (res h u) = res (fun _ hy => h hy : f ⁻¹ᵁ U ≤ f ⁻¹ᵁ V) (pullU f V u) := by sorry
