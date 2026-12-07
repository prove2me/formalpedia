-- Prove2me | Theorems.hex_6f.hex_f8.Thm_GlobalTheory_SplitUniq_split2_unique_skew
-- name    : GlobalTheory.SplitUniq.split2_unique_skew
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T10:05:18.810131+00:00
-- url     : https://prove2.me/theorems/6ff8eb18-0c80-593e-8207-a838d1f32fc9
-- title:
--   Split Uniq: split2 unique skew
-- statement:
--   The Split Uniq construction uses the split2 unique skew property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SplitFunctionsAdaptedPlane.lean#L119-L121
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SplitFunctionsAdaptedPlane.lean#L119-L121

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_f1.hex_32.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TripleAdaptedPlaneLocalFactor
import Definitions.hex_03.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUnipotentHaarDomainStatement
import Definitions.hex_ed.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SplitFunctionsAdaptedPlane
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.SplitUniq
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open GlobalTheory.Doubling (absE)
open Matrix GlobalTheory.LeviLine

theorem GlobalTheory.SplitUniq.split2_unique_skew : GlobalTheory.ThK.KP → ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E) (B : Base F E) (a a' : ℕ) (W : Spc F E (a + a')) (d₁ : ℕ) (W₁ : Spc F E d₁) (H' : Plane E (a + a') d₁) (i₀ i₁ r s r₁ s₁ : ℕ) (X : Chars F E), B.IsGood σ → a' < a → W.IsSkew σ B r s → W₁.IsSkew σ B r₁ s₁ → H'.IsAdapted σ B W W₁ i₀ i₁ → ∀ f fa fb fa' fb' : UA σ W.J → ℂ, Split2 W₁ H' X f fa fb → Split2 W₁ H' X f fa' fb' → fa = fa' ∧ fb = fb' := by sorry
