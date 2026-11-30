-- Prove2me | Theorems.hex_80.hex_ea.Thm_GlobalTheory_CompanionTheory_Ar_Flat_isUnitSec_iff_chart
-- name    : GlobalTheory.CompanionTheory.Ar.Flat.isUnitSec_iff_chart
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T09:55:52.35286+00:00
-- url     : https://prove2.me/theorems/80eae47f-a5c2-4148-aa89-d2a5ced51680
-- title:
--   Flat: is Unit Sec iff chart
-- statement:
--   The Flat construction uses the is Unit Sec iff chart property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/MemOfAevalEqZero.lean#L225-L332
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/MemOfAevalEqZero.lean#L225-L332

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
open UnitChart

theorem GlobalTheory.CompanionTheory.Ar.Flat.isUnitSec_iff_chart (K : Type) [Fintype K] (ι : K → Type) [∀ k, Fintype (ι k)] (Ω : Type) [Field Ω]
    (y : (Σ k, ι k) → Ω) (f g : MRing ι) (df dg : K → ℕ) (_hy : ∀ k, ∃ i, y ⟨k, i⟩ ≠ 0)
    (hf : IsMultiHomog f df) (hg : IsMultiHomog g dg) (hfn : f ∉ mCoordIdeal y) (hgn : g ∉ mCoordIdeal y) :
    IsUnitSec (mCoordIdeal y) f g ↔ ∀ c : ∀ k, ι k, (∀ k, y ⟨k, c k⟩ ≠ 0) →
      aeval y f / aeval y g * ∏ k, y ⟨k, c k⟩ ^ (-((df k : ℤ) - dg k)) ∈ chartRingZ y c ∧
      (aeval y f / aeval y g * ∏ k, y ⟨k, c k⟩ ^ (-((df k : ℤ) - dg k)))⁻¹ ∈ chartRingZ y c := by sorry
