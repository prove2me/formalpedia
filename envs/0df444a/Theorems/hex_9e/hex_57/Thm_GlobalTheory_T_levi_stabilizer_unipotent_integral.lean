-- Prove2me | Theorems.hex_9e.hex_57.Thm_GlobalTheory_T_levi_stabilizer_unipotent_integral
-- name    : GlobalTheory.T.levi_stabilizer_unipotent_integral
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-08T03:11:23.767662+00:00
-- url     : https://prove2.me/theorems/9e574c97-7a36-5bef-a5bb-e802a5fcf183
-- title:
--   T: levi stabilizer unipotent integral
-- statement:
--   The T construction uses the levi stabilizer unipotent integral property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LeviStabilizerUnipotentIntegralStatement.lean#L11-L12
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LeviStabilizerUnipotentIntegralStatement.lean#L11-L12

import Mathlib
import Definitions.hex_bd.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LeviStabilizerUnipotentIntegral
import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_a9.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LeviStabilizerUnipotentIntegralStatement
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

theorem GlobalTheory.T.levi_stabilizer_unipotent_integral : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E) (B : Base F E) (n n₁ : ℕ) (X Y : Spc F E n) (X₁ : Spc F E n₁) (H : Plane E n n₁) (r s i₀ i₁ : ℕ), B.IsGood σ → X.IsHerm σ B r s → (reS X Y).IsHerm σ B r s → H.IsAdapted σ B (reS X Y) X₁ i₀ i₁ → ∀ (K : Subgroup (UA σ X.J)), IsStab (X := X) B K → ∀ m : (AE F E)ˣ → UA σ X₁.J → UA σ X.J, (∀ l g₀, IsLevi (W₁ := X₁) H l g₀ (m l g₀)) → ∀ g : UA σ X.J, ∃ u ∈ unip σ X H, ∃ l g₀, ∃ k ∈ K, g = u * m l g₀ * k := by sorry
