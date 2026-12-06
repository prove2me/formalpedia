-- Prove2me | Theorems.hex_72.hex_03.Thm_GlobalTheory_DblWitt_two_by_two
-- name    : GlobalTheory.DblWitt.two_by_two
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T00:45:41.33462+00:00
-- url     : https://prove2.me/theorems/7203f4c0-eb72-5735-926c-a10ed86571ef
-- title:
--   Dbl Witt: two by two
-- statement:
--   The Dbl Witt construction uses the two by two property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DoubledUnitaryBlockConjugate.lean#L37-L47
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DoubledUnitaryBlockConjugate.lean#L37-L47

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_e2.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LagColsZero
import Definitions.hex_02.hex_de.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUniqueLeviElement
import Definitions.hex_54.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DoubledUnitaryBlockConjugate
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
noncomputable section
open GlobalTheory GlobalTheory.DblWitt
open Matrix GlobalTheory.PlaneLeviExt
variable {E : Type} [Field E] [NumberField E]

theorem GlobalTheory.DblWitt.two_by_two :
    (q₁ᵀ * (hyp : Matrix (Fin 2) (Fin 2) E) * q₁ + -(q₃ᵀ * hyp * q₃) = hyp) ∧ (q₁ᵀ * (hyp : Matrix (Fin 2) (Fin 2) E) * q₂ + -(q₃ᵀ * hyp * q₄) = 0) ∧
    (q₂ᵀ * (hyp : Matrix (Fin 2) (Fin 2) E) * q₁ + -(q₄ᵀ * hyp * q₃) = 0) ∧ (q₂ᵀ * (hyp : Matrix (Fin 2) (Fin 2) E) * q₂ + -(q₄ᵀ * hyp * q₄) = -hyp) ∧
    (q₁ * q₁ᵀ + q₂ * q₂ᵀ = (1 : Matrix (Fin 2) (Fin 2) E)) ∧ (q₁ * q₃ᵀ + q₂ * q₄ᵀ = (0 : Matrix (Fin 2) (Fin 2) E)) ∧
    (q₃ * q₁ᵀ + q₄ * q₂ᵀ = (0 : Matrix (Fin 2) (Fin 2) E)) ∧ (q₃ * q₃ᵀ + q₄ * q₄ᵀ = (1 : Matrix (Fin 2) (Fin 2) E)) ∧
    (q₁ + q₂ = !![(1 : E), 1; 0, 0]) ∧ (q₃ + q₄ = !![(1 : E), -1; 0, 0]) ∧
    ((!![1, 1; 1, -1] : Matrix (Fin 2) (Fin 2) E) * !![2⁻¹, 2⁻¹; 2⁻¹, -2⁻¹] = 1) ∧ ((!![2⁻¹, 2⁻¹; 2⁻¹, -2⁻¹] : Matrix (Fin 2) (Fin 2) E) * !![1, 1; 1, -1] = 1) := by sorry
