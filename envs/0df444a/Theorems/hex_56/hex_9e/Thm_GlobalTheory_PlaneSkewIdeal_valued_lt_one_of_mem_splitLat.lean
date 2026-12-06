-- Prove2me | Theorems.hex_56.hex_9e.Thm_GlobalTheory_PlaneSkewIdeal_valued_lt_one_of_mem_splitLat
-- name    : GlobalTheory.PlaneSkewIdeal.valued_lt_one_of_mem_splitLat
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T23:25:42.898039+00:00
-- url     : https://prove2.me/theorems/569edde0-1ebe-57f1-82ae-b3c9a104980a
-- title:
--   Plane Skew Ideal: valued lt one of mem split Lat
-- statement:
--   The Plane Skew Ideal construction uses the valued lt one of mem split Lat property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AdaptedPlaneSkewIdealCoprimeLt.lean#L129-L145
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AdaptedPlaneSkewIdealCoprimeLt.lean#L129-L145

import Mathlib
import Definitions.hex_41.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocCharEqValZpow
import Definitions.hex_25.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DifferentCoprimeAtGoodPlacesStatement
import Definitions.hex_a1.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdaptedPlaneSkewIdealCoprimeLt
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.UnrEuler Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.AdelicU
open scoped nonZeroDivisors Matrix TensorProduct
open Formalism.L2.Host (aboveF)
noncomputable section
open GlobalTheory GlobalTheory.PlaneSkewIdeal
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E} {n : ℕ}
variable {v : HeightOneSpectrum (𝓞 F)}

theorem GlobalTheory.PlaneSkewIdeal.valued_lt_one_of_mem_splitLat (τ : E →ₐ[F] Fv F v) (L : Submodule (𝓞 E) (Fin n → E)) (c : Fin n → E)
    (h : ∀ z ∈ L, Valued.v (τ (z ⬝ᵥ c)) < 1) {u : Fin n → Fv F v} (hu : u ∈ splitLat τ L) :
    Valued.v (u ⬝ᵥ fun i => τ (c i)) < 1 := by sorry
