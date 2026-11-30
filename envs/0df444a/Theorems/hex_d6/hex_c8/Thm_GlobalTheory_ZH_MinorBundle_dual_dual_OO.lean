-- Prove2me | Theorems.hex_d6.hex_c8.Thm_GlobalTheory_ZH_MinorBundle_dual_dual_OO
-- name    : GlobalTheory.ZH.MinorBundle.dual_dual_OO
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T03:28:26.745822+00:00
-- url     : https://prove2.me/theorems/d6c8bf00-4a64-40b2-a3f0-558772d01d4c
-- title:
--   Minor Bundle: dual dual OO
-- statement:
--   The Minor Bundle construction uses the dual dual OO property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DegenerationProofs/ExistsBundleOfDividingMaximalMinor.lean#L96-L115
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DegenerationProofs/ExistsBundleOfDividingMaximalMinor.lean#L96-L115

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
variable {p : ℕ} [Fact p.Prime] {J : Type} [Fintype J] [DecidableEq J]

theorem GlobalTheory.ZH.MinorBundle.dual_dual_OO {G L : Matrix J J (PadicAlgCl p)} {t : PadicAlgCl p} (ht : t ≠ 0) (hL : L.det ≠ 0)
    (h : ∀ w, w ∈ Submodule.span (OO p) (Set.range G) ↔
      ∀ v ∈ Submodule.span (OO p) (Set.range L), ‖w ⬝ᵥ v‖ ≤ ‖t‖) :
    G.det ≠ 0 ∧ Submodule.span (OO p) (Set.range (t • G⁻¹ᵀ : Matrix J J (PadicAlgCl p))) =
      Submodule.span (OO p) (Set.range L) := by sorry
