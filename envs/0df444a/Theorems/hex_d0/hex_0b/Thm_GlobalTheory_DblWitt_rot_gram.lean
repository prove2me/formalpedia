-- Prove2me | Theorems.hex_d0.hex_0b.Thm_GlobalTheory_DblWitt_rot_gram
-- name    : GlobalTheory.DblWitt.rot_gram
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T01:33:16.489722+00:00
-- url     : https://prove2.me/theorems/d00b0cb4-866f-5cee-b59d-f776f755cfe4
-- title:
--   Dbl Witt: rot gram
-- statement:
--   The Dbl Witt construction uses the rot gram property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DoubledUnitaryBlockConjugate.lean#L55-L60
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DoubledUnitaryBlockConjugate.lean#L55-L60

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_e2.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LagColsZero
import Definitions.hex_02.hex_de.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUniqueLeviElement
import Definitions.hex_54.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DoubledUnitaryBlockConjugate
import Theorems.hex_2a.hex_66.Thm_GlobalTheory_Doubling_IsMaj_dbl
import Theorems.hex_f2.hex_10.Thm_GlobalTheory_LocalQuad_HermClass_Congr_fromBlocks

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

theorem GlobalTheory.DblWitt.rot_gram {d₁ : ℕ} (J₁ : Matrix (Fin d₁) (Fin d₁) E) :
    (rot d₁)ᵀ * dbl (fromBlocks J₁ 0 0 hyp) * rot d₁ = dbl (fromBlocks J₁ 0 0 (hyp : Matrix (Fin 2) (Fin 2) E)) := by sorry
