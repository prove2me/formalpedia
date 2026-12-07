-- Prove2me | Theorems.hex_af.hex_73.Thm_GlobalTheory_T_unipotent_coordinate_levi_conjugation
-- name    : GlobalTheory.T.unipotent_coordinate_levi_conjugation
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T02:10:56.683478+00:00
-- url     : https://prove2.me/theorems/af732e7c-3cd8-54a8-be55-9063d588ffc0
-- title:
--   T: unipotent coordinate levi conjugation
-- statement:
--   The T construction uses the unipotent coordinate levi conjugation property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UnipotentCoordinateLeviConjugationStatement.lean#L14-L19
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UnipotentCoordinateLeviConjugationStatement.lean#L14-L19

import Mathlib
import Definitions.hex_5c.hex_df.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnipotentCoordinateLeviConjugation
import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_92.hex_89.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemImLine
import Definitions.hex_f8.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnipotentCoordinateLeviConjugationStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix ENNReal
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open GlobalTheory.Doubling (absE)
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.unipotent_coordinate_levi_conjugation : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E) (B : Base F E) (b a' : ℕ) (G : Geo σ (b + 2) a') (G₁ : Geo σ b a')
    (H : Plane E (b + 2) b) (H' : Plane E (b + 2 + a') (b + a')), CfgA B G G₁ H H' → B.IsGood σ → G.IsGood B → G₁.IsGood B →
    ∀ (l : (AE F E)ˣ) (g₀ : UA σ G₁.V.J) (h : UA σ G.V.J), IsLevi H l g₀ h → ∀ n : UA σ G.V.J,
    GlobalTheory.ThK.UnipDom.coA σ G.V.J H (h * n * h⁻¹) = l.1 • ((mat g₀⁻¹)ᵀ *ᵥ GlobalTheory.ThK.UnipDom.coA σ G.V.J H n) ∧
    GlobalTheory.ThK.UnipDom.coC σ G.V.J H (h * n * h⁻¹) = l.1 * cA σ l.1 * GlobalTheory.ThK.UnipDom.coC σ G.V.J H n := by sorry
