-- Prove2me | Theorems.hex_6c.hex_0a.Thm_GlobalTheory_Mass_OnePlace_exists_lam
-- name    : GlobalTheory.Mass.OnePlace.exists_lam
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T00:58:47.560239+00:00
-- url     : https://prove2.me/theorems/6c0a874a-eec7-4bf9-bced-991ef5830cc6
-- title:
--   One Place: exists lam
-- statement:
--   The One Place construction uses the exists lam property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/UnitaryTranspose.lean#L62-L87
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/UnitaryTranspose.lean#L62-L87

import Mathlib
import Definitions.hex_a4.hex_2b.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ClassMassEqSumOfBijective
import Definitions.hex_f1.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsUnitaryClassRepTrivialAtCm
import Definitions.hex_b5.hex_a9.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_ClassSet
import Definitions.hex_8b.hex_79.Def_Formalism_HermitianLattices_HermitianLatticesProofs_LocBasic
import Definitions.hex_f1.hex_69.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_UnitaryTranspose
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam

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
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
local notation "𝔸" => FiniteAdeleRing (𝓞 F) F
local notation "𝒜" => E ⊗[F] FiniteAdeleRing (𝓞 F) F
local notation "𝒮" => tensInt (F := F) (FiniteAdeleRing (𝓞 F) F) (intOE E) (intAd F)
local notation "ιA" => inclE (F := F) (E := E) (FiniteAdeleRing (𝓞 F) F)

theorem GlobalTheory.Mass.OnePlace.exists_lam (c : E →ₐ[F] E) (hc : ∀ x, c (c x) = x) (hne : ∃ z, c z ≠ z)
    (v : HeightOneSpectrum (𝓞 F)) {n : ℕ} (h : Matrix (Fin n) (Fin n) 𝒜) :
    ∃ lam : E, lam * c lam = 1 ∧ IsUnit (1 + ιA lam • (afsplitEps E v • h +
      (1 - afsplitEps E v) • (1 : Matrix (Fin n) (Fin n) 𝒜))).det := by sorry
