-- Prove2me | Theorems.hex_6e.hex_56.Thm_GlobalTheory_ArchOrth_sum_expand
-- name    : GlobalTheory.ArchOrth.sum_expand
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T06:45:45.826305+00:00
-- url     : https://prove2.me/theorems/6e5645e6-d873-5dc0-8adc-4649382d053c
-- title:
--   Arch Orth: sum expand
-- statement:
--   The Arch Orth construction uses the sum expand property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ArchimedeanNormWittColumnTranslate.lean#L43-L58
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ArchimedeanNormWittColumnTranslate.lean#L43-L58

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_e6.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EisAtMinusRho
import Definitions.hex_12.hex_af.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoreConcl
import Definitions.hex_c9.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsTransv
import Definitions.hex_5c.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsLineReps
import Definitions.hex_68.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WittFrameFirstColumnsNeZero
import Definitions.hex_4c.hex_76.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ArchimedeanNormWittColumnTranslate
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.AdelicU GlobalTheory.SiegelSet GlobalTheory.EisRes
open GlobalTheory.Doubling (absE)
noncomputable section
open GlobalTheory GlobalTheory.ArchOrth
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]

theorem GlobalTheory.ArchOrth.sum_expand {A : Type} [CommRing A] (s : A →+* A) (hs : ∀ x, s (s x) = x) {n : ℕ}
    (B : Matrix (Fin n) (Fin n) A) (v u : Fin n → A) (c : A)
    (hT : ∑ i, s ((B *ᵥ v) i) * (B *ᵥ u) i = 0) :
    ∑ i, (B *ᵥ (v + c • u)) i * s ((B *ᵥ (v + c • u)) i) =
      ∑ i, (B *ᵥ v) i * s ((B *ᵥ v) i) + c * s c * ∑ i, (B *ᵥ u) i * s ((B *ᵥ u) i) := by sorry
