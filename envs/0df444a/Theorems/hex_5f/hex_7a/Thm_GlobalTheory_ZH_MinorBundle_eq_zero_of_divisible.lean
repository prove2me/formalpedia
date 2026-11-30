-- Prove2me | Theorems.hex_5f.hex_7a.Thm_GlobalTheory_ZH_MinorBundle_eq_zero_of_divisible
-- name    : GlobalTheory.ZH.MinorBundle.eq_zero_of_divisible
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T03:26:58.609179+00:00
-- url     : https://prove2.me/theorems/5f7a84d2-254d-5331-8670-9202b9dd5e77
-- title:
--   Minor Bundle: eq zero of divisible
-- statement:
--   The Minor Bundle construction uses the eq zero of divisible property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DegenerationProofs/ExistsBundleOfDividingMaximalMinor.lean#L179-L188
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DegenerationProofs/ExistsBundleOfDividingMaximalMinor.lean#L179-L188

import Mathlib
import Definitions.hex_00.hex_46.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_ArithBase
import Definitions.hex_eb.hex_40.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_SpanEqSpanMinor
import Definitions.hex_72.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsAdaptedBasisTestLattice
import Definitions.hex_fa.hex_49.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsBundleOfDividingMaximalMinor
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.ZH
open Classical
open Matrix GlobalTheory.ZH.DualLattice
noncomputable section
open GlobalTheory GlobalTheory.ZH GlobalTheory.ZH.MinorBundle

theorem GlobalTheory.ZH.MinorBundle.eq_zero_of_divisible {X : Type} [AddCommGroup X] [Module.Free ℤ X] {m : ℕ} (hm : 2 ≤ m)
    (h : ∀ x : X, ∃ x', m • x' = x) (x : X) : x = 0 := by sorry
