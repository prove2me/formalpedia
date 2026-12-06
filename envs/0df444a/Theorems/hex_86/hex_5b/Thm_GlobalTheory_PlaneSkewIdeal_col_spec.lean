-- Prove2me | Theorems.hex_86.hex_5b.Thm_GlobalTheory_PlaneSkewIdeal_col_spec
-- name    : GlobalTheory.PlaneSkewIdeal.col_spec
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T23:25:42.695997+00:00
-- url     : https://prove2.me/theorems/865b36b9-36f3-5be2-a1ee-a98ce448d0af
-- title:
--   Plane Skew Ideal: col spec
-- statement:
--   The Plane Skew Ideal construction uses the col spec property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AdaptedPlaneSkewIdealCoprimeLt.lean#L147-L172
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AdaptedPlaneSkewIdealCoprimeLt.lean#L147-L172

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

theorem GlobalTheory.PlaneSkewIdeal.col_spec {τ : E →ₐ[F] Fv F v} {L : Submodule (𝓞 E) (Fin n → E)} {β : GL (Fin n) (Fv F v)}
    (hβ : IsSplitBasis τ L β) {x : Fin n → E} {i : Fin n} (hx : ∀ r, β.1 r i = τ (x r)) :
    (∀ s : E, s • x ∈ L → Valued.v (τ s) ≤ 1) ∧
      ∀ c : Fin n → E, Valued.v (τ (x ⬝ᵥ c)) = 1 → ∃ z ∈ L, 1 ≤ Valued.v (τ (z ⬝ᵥ c)) := by sorry
