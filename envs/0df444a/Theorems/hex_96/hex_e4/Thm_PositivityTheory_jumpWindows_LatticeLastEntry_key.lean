-- Prove2me | Theorems.hex_96.hex_e4.Thm_PositivityTheory_jumpWindows_LatticeLastEntry_key
-- name    : PositivityTheory.jumpWindows.LatticeLastEntry.key
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T05:26:47.678135+00:00
-- url     : https://prove2.me/theorems/96e40808-29bc-5247-8314-9df78de0a6db
-- title:
--   Lattice Last Entry: key
-- statement:
--   The Lattice Last Entry construction uses the key property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PublishedTheorems/SmoothVectorEstimates/LatticeLastEntry.lean#L88-L98
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PublishedTheorems/SmoothVectorEstimates/LatticeLastEntry.lean#L88-L98

import Definitions.hex_23.hex_de.Def_Development_WeilBound_CoreStatements_PublishedTheorems_SmoothVectorEstimates_MirabolicColumnBlock
import Definitions.hex_a8.hex_0e.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_IsOpenKerFinIdele
import Definitions.hex_30.hex_14.Def_Development_WeilBound_CoreStatements_PublishedTheorems_SmoothVectorEstimates_LatticeLastEntry
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix GlobalTheory.CuspGeneric Topology
open scoped ContDiff
set_option linter.unusedSectionVars false
open PositivityTheory PositivityTheory.jumpWindows
open PositivityTheory.jumpWindows.LatticeLastEntry
open ValuativeRel
variable {R : Type} [CommRing R] {a m : ℕ}

theorem PositivityTheory.jumpWindows.LatticeLastEntry.key (hS : MirabolicColumnBlock) (hk : m + 1 < a) (χ : AddChar R ℂ) {X : Type} [AddCommGroup X] [Module ℂ X]
    (ρ : Representation ℂ (GL (Fin a) R) X) (Y : Submodule ℂ X) (hY : ∀ g, ∀ x ∈ Y, ρ g x ∈ Y)
    (Λ : X →ₗ[ℂ] ℂ) (hΛ : ∀ x ∈ Y, ∀ y : UnipotentBlockColumnIndex a (m + 1) (m + 1) → R,
      Λ (ρ (blkU y) x) = χ (lastE (m + 1) y) * Λ x)
    (h : GL (Fin a) R) (hh : GlobalTheory (m + 1) h) (x : X) (hx : x ∈ Y) (y : UnipotentBlockColumnIndex a (m + 1) (m + 1) → R) :
    Λ (ρ h (ρ (blkU y) x)) = χ (dotp (rowOf hk h) y) * Λ (ρ h x) := by sorry
