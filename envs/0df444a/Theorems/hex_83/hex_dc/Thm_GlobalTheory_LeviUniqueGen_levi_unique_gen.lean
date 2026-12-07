-- Prove2me | Theorems.hex_83.hex_dc.Thm_GlobalTheory_LeviUniqueGen_levi_unique_gen
-- name    : GlobalTheory.LeviUniqueGen.levi_unique_gen
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T09:32:12.413556+00:00
-- url     : https://prove2.me/theorems/83dc3112-46c4-5aad-ae65-32dcd044793d
-- title:
--   Levi Unique Gen: levi unique gen
-- statement:
--   The Levi Unique Gen construction uses the levi unique gen property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LeviElementUniqueBis.lean#L12-L27
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LeviElementUniqueBis.lean#L12-L27

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_f5.hex_30.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConfigAHaarUnfoldingMeasure
import Definitions.hex_38.hex_70.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LeviElementUniqueBis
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
open GlobalTheory GlobalTheory.LeviUniqueGen

theorem GlobalTheory.LeviUniqueGen.levi_unique_gen : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E) (B : Base F E) (n n₁ : ℕ) (X Y : Spc F E n) (X₁ : Spc F E n₁) (H : Plane E n n₁) (r s i₀ i₁ : ℕ), B.IsGood σ → X.IsHerm σ B r s → (reS X Y).IsHerm σ B r s → H.IsAdapted σ B (reS X Y) X₁ i₀ i₁ → ∀ (t : (AE F E)ˣ) (h₁ : UA σ X₁.J) (h h' : UA σ X.J), IsLevi (W₁ := X₁) H t h₁ h → IsLevi (W₁ := X₁) H t h₁ h' → h = h' := by sorry
