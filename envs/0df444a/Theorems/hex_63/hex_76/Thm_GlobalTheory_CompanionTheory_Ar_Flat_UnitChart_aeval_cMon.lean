-- Prove2me | Theorems.hex_63.hex_76.Thm_GlobalTheory_CompanionTheory_Ar_Flat_UnitChart_aeval_cMon
-- name    : GlobalTheory.CompanionTheory.Ar.Flat.UnitChart.aeval_cMon
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T09:20:22.967947+00:00
-- url     : https://prove2.me/theorems/6376a0d6-37c1-42e3-83da-25857c742dea
-- title:
--   Unit Chart: aeval c Mon
-- statement:
--   The Unit Chart construction uses the aeval c Mon property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/MemOfAevalEqZero.lean#L97-L99
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/MemOfAevalEqZero.lean#L97-L99

import Mathlib
import Definitions.hex_bf.hex_6c.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_ExistsPowSubMemSpanOfIsUnitModOfIsAlgClosed
import Definitions.hex_6d.hex_8a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArithmeticIntersection_RationalSections_ThmISt
import Definitions.hex_c9.hex_f4.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_MemOfAevalEqZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Flat
open MvPolynomial NumberField ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI.I2
open GlobalTheory.CompanionTheory.Ar.Flat.UnitChart
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)] {Ω : Type} [Field Ω]

theorem GlobalTheory.CompanionTheory.Ar.Flat.UnitChart.aeval_cMon (y : (Σ k, ι k) → Ω) (c : ∀ k, ι k) (m : K → ℕ) :
    aeval y (cMon c m) = ∏ k, y ⟨k, c k⟩ ^ m k := by sorry
