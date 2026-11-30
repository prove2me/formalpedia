-- Prove2me | Theorems.hex_d8.hex_8e.Thm_GlobalTheory_CompanionTheory_Ar_Flat_kappa_conj
-- name    : GlobalTheory.CompanionTheory.Ar.Flat.kappa_conj
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T10:25:33.033628+00:00
-- url     : https://prove2.me/theorems/d88eca2d-c498-5a25-906d-2306d7726c5d
-- title:
--   Flat: kappa conj
-- statement:
--   The Flat construction uses the kappa conj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/NormScaleConjugateInvariant.lean#L13-L28
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/NormScaleConjugateInvariant.lean#L13-L28

import Mathlib
import Definitions.hex_bf.hex_6c.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_ExistsPowSubMemSpanOfIsUnitModOfIsAlgClosed
import Definitions.hex_6d.hex_8a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArithmeticIntersection_RationalSections_ThmISt
import Definitions.hex_cd.hex_87.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsComplexPointNonvanishingStatement
import Definitions.hex_a7.hex_35.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ComplexPointConjugate
import Definitions.hex_94.hex_bf.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_NormScaleConjugateInvariant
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

theorem GlobalTheory.CompanionTheory.Ar.Flat.kappa_conj : ∀ (K : Type) [Fintype K] (ι : K → Type) [∀ k, Fintype (ι k)] (Ω : Type) [Field Ω] (F : Type)
    [Field F] [NumberField F] (y : (Σ k, ι k) → Ω) (φ : F →+* Ω) (A : HermLine ι) (M : ℕ) (f g : MRing ι) (dg : K → ℕ)
    (κ : (F →+* ℂ) → ℝ), OverInt y φ → 0 < M → IsMultiHomog g dg → g ∉ mCoordIdeal y → IsConjInvariantH A →
    (∀ σ, 0 < κ σ) → (∀ σ z, PtOver y φ σ z → ‖evC z f‖ = (κ σ * A.h z) ^ M * ‖evC z g‖) →
    ∀ σ, κ (ComplexEmbedding.conjugate σ) = κ σ := by sorry
