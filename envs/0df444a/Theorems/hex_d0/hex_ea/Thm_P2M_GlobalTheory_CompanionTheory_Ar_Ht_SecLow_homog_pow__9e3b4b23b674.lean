-- Prove2me | Theorems.hex_d0.hex_ea.Thm_P2M_GlobalTheory_CompanionTheory_Ar_Ht_SecLow_homog_pow__9e3b4b23b674
-- name    : P2M_GlobalTheory_CompanionTheory_Ar_Ht_SecLow_homog_pow__9e3b4b23b674
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T10:31:04.438751+00:00
-- url     : https://prove2.me/theorems/d0eadfbe-0c59-5293-a5bd-1278ed2f4657
-- title:
--   P2 M Global Theory Companion Theory Ar Ht Sec Low homog pow  9e3b4b23b674: P2 M Global Theory Companion Theory Ar Ht Sec Low homog pow  9e3b4b23b674
-- statement:
--   The P2 M Global Theory Companion Theory Ar Ht Sec Low homog pow  9e3b4b23b674 construction uses the P2 M Global Theory Companion Theory Ar Ht Sec Low homog pow  9e3b4b23b674 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/HeightLowerBoundChartNorm.lean#L144-L150
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/HeightLowerBoundChartNorm.lean#L144-L150

import Mathlib
import Definitions.hex_61.hex_9e.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_ArchBetween
import Definitions.hex_fc.hex_0a.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsFormNotInCoordIdeal
import Definitions.hex_44.hex_fc.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_HeightLowerBoundChartNorm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Ht GlobalTheory.CompanionTheory.Ar.Ht.SecLow
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo NumberField GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Top GlobalTheory.CompanionTheory.Ar.Small GlobalTheory.CompanionTheory.Ar.Cmp
  GlobalTheory.CompanionTheory.Ar.Ht GlobalTheory.CompanionTheory.Ar.Flat.UnitChart GlobalTheory.CompanionTheory.Ar.Flat.CptIn.Intr
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)] {Ω : Type} [Field Ω]
variable {L : Type} [Field L] [NumberField L]

theorem P2M_GlobalTheory_CompanionTheory_Ar_Ht_SecLow_homog_pow__9e3b4b23b674 {g : MRing ι} {d : K → ℕ} (hg : IsMultiHomog g d) (n : ℕ) :
    IsMultiHomog (g ^ n) (n • d) := by sorry

alias «GlobalTheory».«CompanionTheory».«Ar».«Ht».«SecLow».«homog_pow'» := P2M_GlobalTheory_CompanionTheory_Ar_Ht_SecLow_homog_pow__9e3b4b23b674
