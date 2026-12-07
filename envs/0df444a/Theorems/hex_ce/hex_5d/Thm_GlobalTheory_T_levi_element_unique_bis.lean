-- Prove2me | Theorems.hex_ce.hex_5d.Thm_GlobalTheory_T_levi_element_unique_bis
-- name    : GlobalTheory.T.levi_element_unique_bis
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T09:34:25.47593+00:00
-- url     : https://prove2.me/theorems/ce5db116-448c-5ce0-999c-86288bde6642
-- title:
--   T: levi element unique bis
-- statement:
--   The T construction uses the levi element unique bis property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LeviElementUniqueBisStatement.lean#L12-L13
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LeviElementUniqueBisStatement.lean#L12-L13

import Mathlib
import Definitions.hex_38.hex_70.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LeviElementUniqueBis
import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_ce.hex_06.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LeviElementUniqueBisStatement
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

theorem GlobalTheory.T.levi_element_unique_bis : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E) (B : Base F E) (n n₁ : ℕ) (X Y : Spc F E n) (X₁ : Spc F E n₁) (H : Plane E n n₁) (r s i₀ i₁ : ℕ), B.IsGood σ → X.IsHerm σ B r s → (reS X Y).IsHerm σ B r s → H.IsAdapted σ B (reS X Y) X₁ i₀ i₁ → ∀ (t : (AE F E)ˣ) (h₁ : UA σ X₁.J) (h h' : UA σ X.J), IsLevi (W₁ := X₁) H t h₁ h → IsLevi (W₁ := X₁) H t h₁ h' → h = h' := by sorry
