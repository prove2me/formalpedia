-- Prove2me | Theorems.hex_82.hex_76.Thm_GlobalTheory_Mass_OnePlace_weak_approx_at
-- name    : GlobalTheory.Mass.OnePlace.weak_approx_at
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T00:42:19.214125+00:00
-- url     : https://prove2.me/theorems/827657cf-2453-5a9c-9896-0f903803e1ec
-- title:
--   One Place: weak approx at
-- statement:
--   The One Place construction uses the weak approx at property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/UnitaryTranspose.lean#L91-L131
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/UnitaryTranspose.lean#L91-L131

import Mathlib
import Definitions.hex_a4.hex_2b.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ClassMassEqSumOfBijective
import Definitions.hex_f1.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsUnitaryClassRepTrivialAtCm
import Definitions.hex_b5.hex_a9.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_ClassSet
import Definitions.hex_8b.hex_79.Def_Formalism_HermitianLattices_HermitianLatticesProofs_LocBasic
import Definitions.hex_f1.hex_69.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_UnitaryTranspose
import Theorems.hex_08.hex_d0.Thm_Formalism_L2_Pj_OverLa_bc

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Mass GlobalTheory.Mass.OnePlace
open NumberField IsDedekindDomain Formalism.UG Formalism.UG.P GlobalTheory.NormSum.RepAt
open scoped TensorProduct Matrix

theorem GlobalTheory.Mass.OnePlace.weak_approx_at : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E), (∀ e, σ (σ e) = e) → (∃ z, σ z ≠ z) → ∀ (n : ℕ) (J : Matrix (Fin n) (Fin n) E), IsHerm (σ : E →+* E) J → J.det ≠ 0 → ∀ (v : HeightOneSpectrum (𝓞 F)) (D : ℕ), 0 < D → ∀ g ∈ UPts σ J (FiniteAdeleRing (𝓞 F) F), ∃ γ ∈ UJ (σ : E →+* E) J, ∃ X : Matrix (Fin n) (Fin n) (E ⊗[F] FiniteAdeleRing (𝓞 F) F), (∀ i j, X i j ∈ tensInt (F := F) (FiniteAdeleRing (𝓞 F) F) (intOE E) (intAd F)) ∧ afsplitEps E v • ((bc (inclE (F := F) (FiniteAdeleRing (𝓞 F) F)) γ * g).1 - 1) = D • X := by sorry
