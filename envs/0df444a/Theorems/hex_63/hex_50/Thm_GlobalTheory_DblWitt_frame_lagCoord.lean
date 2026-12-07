-- Prove2me | Theorems.hex_63.hex_50.Thm_GlobalTheory_DblWitt_frame_lagCoord
-- name    : GlobalTheory.DblWitt.frame_lagCoord
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T01:33:39.283377+00:00
-- url     : https://prove2.me/theorems/63507db1-4c39-5432-a3e7-c6685b14e5e0
-- title:
--   Dbl Witt: frame lag Coord
-- statement:
--   The Dbl Witt construction uses the frame lag Coord property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DoubledUnitaryBlockConjugate.lean#L95-L104
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DoubledUnitaryBlockConjugate.lean#L95-L104

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_e2.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LagColsZero
import Definitions.hex_02.hex_de.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUniqueLeviElement
import Definitions.hex_54.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DoubledUnitaryBlockConjugate
import Theorems.hex_f2.hex_10.Thm_GlobalTheory_LocalQuad_HermClass_Congr_fromBlocks
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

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

theorem GlobalTheory.DblWitt.frame_lagCoord {E : Type} [Field E] [NumberField E] {d d₁ : ℕ} (H' : Plane E d d₁) :
    (fromBlocks (frame H') 0 0 (frame H') : Matrix (Fin d ⊕ Fin d) ((Fin d₁ ⊕ Fin 2) ⊕ (Fin d₁ ⊕ Fin 2)) E) *
      (lagCoord d₁ : Matrix ((Fin d₁ ⊕ Fin 2) ⊕ (Fin d₁ ⊕ Fin 2)) (Fin 2 ⊕ Fin d₁) E) =
      GlobalTheory.DblSiegel.lagCols H'.x H'.ι := by sorry
