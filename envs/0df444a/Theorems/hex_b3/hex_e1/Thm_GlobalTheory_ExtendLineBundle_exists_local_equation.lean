-- Prove2me | Theorems.hex_b3.hex_e1.Thm_GlobalTheory_ExtendLineBundle_exists_local_equation
-- name    : GlobalTheory.ExtendLineBundle.exists_local_equation
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-24T13:17:30.558473+00:00
-- url     : https://prove2.me/theorems/b3e1526d-e941-41c3-a465-3439adab5d60
-- title:
--   Extend Line Bundle: exists local equation
-- statement:
--   The Extend Line Bundle construction uses the exists local equation property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/AbelianSchemeLawProofs/ExistsLineBundleExtension.lean#L145-L212
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/AbelianSchemeLawProofs/ExistsLineBundleExtension.lean#L145-L212

import Mathlib
import Definitions.hex_3c.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_SecBaseChangeAnySt
import Definitions.hex_13.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_ExistsLineBundleExtension
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace Opposite
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi
noncomputable section
open GlobalTheory GlobalTheory.ExtendLineBundle
variable {X Y : Scheme.{0}} [IsIntegral X]

theorem GlobalTheory.ExtendLineBundle.exists_local_equation [NoetherianSpace X] {T : Set (X.Opens × X.functionFieldˣ)}
    (hT : Compatible T) (x : X) [UniqueFactorizationMonoid (X.presheaf.stalk x)] :
    ∃ (W : X.Opens) (h : X.functionFieldˣ), x ∈ W ∧
      ∀ p ∈ T, ∀ y, y ∈ W → y ∈ p.1 → h / p.2 ∈ localUnits y := by sorry
