-- Prove2me | Theorems.hex_6d.hex_9c.Thm_GlobalTheory_ArchOrth_cross_eq
-- name    : GlobalTheory.ArchOrth.cross_eq
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T06:46:01.49612+00:00
-- url     : https://prove2.me/theorems/6d9c94d6-eecc-5063-a0f5-df6b2c5917d6
-- title:
--   Arch Orth: cross eq
-- statement:
--   The Arch Orth construction uses the cross eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ArchimedeanNormWittColumnTranslate.lean#L60-L69
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ArchimedeanNormWittColumnTranslate.lean#L60-L69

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

theorem GlobalTheory.ArchOrth.cross_eq {A : Type} [CommRing A] (s : A →+* A) {n : ℕ} (B : Matrix (Fin n) (Fin n) A) (v u : Fin n → A) :
    ∑ i, s ((B *ᵥ v) i) * (B *ᵥ u) i = ∑ j, s (v j) * ((Formalism.UG.cT s B * B) *ᵥ u) j := by sorry
