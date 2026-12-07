-- Prove2me | Theorems.hex_7d.hex_2f.Thm_GlobalTheory_T_line_stabilizer_orthogonal_unique
-- name    : GlobalTheory.T.line_stabilizer_orthogonal_unique
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T07:01:36.316081+00:00
-- url     : https://prove2.me/theorems/7d2f2b3d-2541-5306-b218-93965a9806dc
-- title:
--   T: line stabilizer orthogonal unique
-- statement:
--   The T construction uses the line stabilizer orthogonal unique property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LineStabilizerOrthogonalUniqueStatement.lean#L12-L13
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LineStabilizerOrthogonalUniqueStatement.lean#L12-L13

import Mathlib
import Definitions.hex_bf.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LineStabilizerOrthogonalUnique
import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_dc.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MatHomOfGAdSymm
import Definitions.hex_c2.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LineStabilizerOrthogonalUniqueStatement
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

theorem GlobalTheory.T.line_stabilizer_orthogonal_unique : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E) (B : Base F E) (n n₁ : ℕ) (X Y : Spc F E n) (X₁ : Spc F E n₁) (H : Plane E n n₁) (r s i₀ i₁ : ℕ), B.IsGood σ → X.IsHerm σ B r s → H.IsAdapted σ B (reS X Y) X₁ i₀ i₁ → ∀ p ∈ GlobalTheory.IwLine.lineStab σ X.J H.x, ∀ G G' : Matrix (Fin n₁) (Fin n₁) (AE F E), (∀ z : Fin n₁ → AE F E, ∃ a : AE F E, mat p *ᵥ (incM F H.ι *ᵥ z) = incM F H.ι *ᵥ (G *ᵥ z) + a • incV F H.x) → (∀ z : Fin n₁ → AE F E, ∃ a : AE F E, mat p⁻¹ *ᵥ (incM F H.ι *ᵥ z) = incM F H.ι *ᵥ (G' *ᵥ z) + a • incV F H.x) → ∃ g₀ : UA σ X₁.J, mat g₀ = G := by sorry
