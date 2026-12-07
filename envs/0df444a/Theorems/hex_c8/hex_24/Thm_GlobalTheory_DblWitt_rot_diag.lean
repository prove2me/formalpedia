-- Prove2me | Theorems.hex_c8.hex_24.Thm_GlobalTheory_DblWitt_rot_diag
-- name    : GlobalTheory.DblWitt.rot_diag
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T01:35:24.648661+00:00
-- url     : https://prove2.me/theorems/c82415fa-0e57-509d-a4da-becbc2b29a44
-- title:
--   Dbl Witt: rot diag
-- statement:
--   The Dbl Witt construction uses the rot diag property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DoubledUnitaryBlockConjugate.lean#L69-L81
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DoubledUnitaryBlockConjugate.lean#L69-L81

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

theorem GlobalTheory.DblWitt.rot_diag (d₁ : ℕ) :
    (rot d₁ : Matrix ((Fin d₁ ⊕ Fin 2) ⊕ (Fin d₁ ⊕ Fin 2)) ((Fin d₁ ⊕ Fin 2) ⊕ (Fin d₁ ⊕ Fin 2)) E) *
      (diagCols (Fin d₁ ⊕ Fin 2) : Matrix ((Fin d₁ ⊕ Fin 2) ⊕ (Fin d₁ ⊕ Fin 2)) (Fin d₁ ⊕ Fin 2) E) =
      (lagCoord d₁ : Matrix ((Fin d₁ ⊕ Fin 2) ⊕ (Fin d₁ ⊕ Fin 2)) (Fin 2 ⊕ Fin d₁) E) *
        (sd d₁ : Matrix (Fin 2 ⊕ Fin d₁) (Fin d₁ ⊕ Fin 2) E) := by sorry
