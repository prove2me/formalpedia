-- Prove2me | Theorems.hex_66.hex_3f.Thm_GlobalTheory_CompanionTheory_RgFl_exists_op_unit
-- name    : GlobalTheory.CompanionTheory.RgFl.exists_op_unit
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T17:11:24.11049+00:00
-- url     : https://prove2.me/theorems/663f3cee-eec0-5c22-a1b1-9853ac839690
-- title:
--   Rg Fl: exists op unit
-- statement:
--   The Rg Fl construction uses the exists op unit property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/SpectralGeometry/LocalGlobalProofs/StableLattices/OperatorStatement.lean#L32-L70
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/SpectralGeometry/LocalGlobalProofs/StableLattices/OperatorStatement.lean#L32-L70

import Mathlib
import Definitions.hex_d3.hex_bd.Def_CompanionTheory_RealGroups_UnitaryAdmissibility_ArchimedeanUnitaryDual_StDefinite
import Definitions.hex_99.hex_88.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_OperatorStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CompanionTheory.Rg.Fl GlobalTheory.AutomorphicL2Unitary GlobalTheory.OpTrace GlobalTheory.AutMult
open scoped InnerProductSpace
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RgFl
variable {G X H : Type} [Group G] [TopologicalSpace G] [NormedAddCommGroup X] [InnerProductSpace ℂ X]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {δ : G →* (X →L[ℂ] X)} {ρ : G →* (H →L[ℂ] H)}

theorem GlobalTheory.CompanionTheory.RgFl.exists_op_unit (hδ : IsIrrUnitary δ) (hρ : IsUnitaryRep ρ) (y : X) {u : X} (hu : ‖u‖ = 1) :
    ∃ A : H →L[ℂ] H, ∀ T ∈ homIn δ ρ ⊤, ∀ x, A (T x) = ⟪u, x⟫_ℂ • T y := by sorry
