-- Prove2me | Theorems.hex_9a.hex_52.Thm_GlobalTheory_T_intersection_family_place_weight
-- name    : GlobalTheory.T.intersection_family_place_weight
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T02:38:44.44105+00:00
-- url     : https://prove2.me/theorems/9a52c9ea-b830-5721-86b7-911f0080c833
-- title:
--   T: intersection family place weight
-- statement:
--   The T construction uses the intersection family place weight property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/IntersectionFamilyPlaceWeightStatement.lean#L8-L9
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/IntersectionFamilyPlaceWeightStatement.lean#L8-L9

import Mathlib
import Definitions.hex_ba.hex_a0.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_IntersectionFamilyPlaceWeight
import Mathlib
import Definitions.hex_bf.hex_6c.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_ExistsPowSubMemSpanOfIsUnitModOfIsAlgClosed
import Definitions.hex_6d.hex_8a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArithmeticIntersection_RationalSections_ThmISt
import Definitions.hex_c6.hex_44.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_IntersectionFamilyPlaceWeightStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial NumberField ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI.I2 GlobalTheory.CompanionTheory.Ar.Flat
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.intersection_family_place_weight : PtsIntegrableStatement → ∀ (K : Type) [Fintype K] (ι : K → Type) [∀ k, Fintype (ι k)] (Ω : Type) [Field Ω] (F : Type) [Field F] [NumberField F] (y : (Σ k, ι k) → Ω) (φ : F →+* Ω) (I : Ideal (MRing ι) → (n : ℕ) → (Fin n → HermLine ι) → ℝ) (W : Ideal (MRing ι)) (n : ℕ) (L : Fin n → HermLine ι) (d : ℕ) (t : (F →+* ℂ) → ℝ) (u : ((Σ k, ι k) → ℂ) → ℝ), IsIntersectionFamily I → IsArithVar (mCoordIdeal y) d → OverInt y φ → mCoordIdeal y ≤ W → IsArithVar W (n + 1) → (∀ j, IsSmoothHerm (L j)) → (∀ σ, t (ComplexEmbedding.conjugate σ) = t σ) → (∀ σ z, PtOver y φ σ z → u z = t σ) → ptsIntegral W (pot L) u = meanEmb t * ptsIntegral W (pot L) (fun _ => 1) := by sorry
