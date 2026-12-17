-- Prove2me | Theorems.hex_b4.hex_b7.Thm_GlobalTheory_CompanionTheory_Ar_ClosLoc_exists_localRing
-- name    : GlobalTheory.CompanionTheory.Ar.ClosLoc.exists_localRing
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T07:30:06.294227+00:00
-- url     : https://prove2.me/theorems/b4b7be85-d39b-5266-af27-bd9ba4a77b19
-- title:
--   Clos Loc: exists local Ring
-- statement:
--   The Clos Loc construction uses the exists local Ring property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/LocalSubringCoordRatioValue.lean#L132-L144
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/LocalSubringCoordRatioValue.lean#L132-L144

import Mathlib
import Definitions.hex_6f.hex_bb.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_HasMultiplier
import Definitions.hex_86.hex_6d.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_MemPtsOverOfMemMcPts
import Definitions.hex_e6.hex_e6.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_OneMemChartLatNm
import Definitions.hex_ed.hex_08.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LocalSubringCoordRatioValue
import Theorems.hex_1c.hex_63.Thm_GlobalTheory_FibreAcyclic_exists_localRing
import Theorems.hex_af.hex_8e.Thm_GlobalTheory_KeyLine_exists_localRing
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo GlobalTheory.CompanionTheory.Ar
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.ClosLoc
open GlobalTheory.CompanionTheory.Ar.Top GlobalTheory.CompanionTheory.Ar.Small GlobalTheory.CompanionTheory.Ar.Cmp GlobalTheory.CompanionTheory.Ar.Ht GlobalTheory.CompanionTheory.Ar.Flat.UnitChart

theorem GlobalTheory.CompanionTheory.Ar.ClosLoc.exists_localRing : ∀ (K : Type) [Fintype K] (J : K → Type) [∀ k, Fintype (J k)] (Ω : Type) [Field Ω] (y : (Σ k, J k) → Ω) (L : Type) [Field L] (z : (Σ k, J k) → L), z ∈ Small.ptsOver L (mCoordIdeal y) → ∃ (A : Subring Ω) (_ : IsLocalRing A), (∀ (k : K) (a b : J k), z ⟨k, b⟩ ≠ 0 → y ⟨k, b⟩ ≠ 0 ∧ y ⟨k, a⟩ / y ⟨k, b⟩ ∈ A) ∧ (∀ n : ℕ, (n : L) ≠ 0 → (n : Ω) ≠ 0 ∧ (n : Ω)⁻¹ ∈ A) ∧ ∀ s ∈ A, s⁻¹ ∈ A → s ≠ 0 → ∃ w : L, w ≠ 0 ∧ Small.HasVal y (0 : K → ℤ) s z w := by sorry
