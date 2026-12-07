-- Prove2me | Theorems.hex_8f.hex_81.Thm_GlobalTheory_T_det_ne_zero_of_hasSig_divisor
-- name    : GlobalTheory.T.det_ne_zero_of_hasSig_divisor
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T01:16:39.662944+00:00
-- url     : https://prove2.me/theorems/8f810735-b343-53ff-bbac-0f124d3f2b2c
-- title:
--   T: det ne zero of has Sig divisor
-- statement:
--   The T construction uses the det ne zero of has Sig divisor property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DetNeZeroOfHasSigStatement.lean#L13-L14
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DetNeZeroOfHasSigStatement.lean#L13-L14

import Mathlib
import Definitions.hex_35.hex_04.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DetNeZeroOfHasSig
import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_ed.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DetNeZeroOfHasSigStatement
import Theorems.hex_fe.hex_fb.Thm_GlobalTheory_LocalQuad_HermClass_Congr_det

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
open GlobalTheory.Doubling (absE)
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.det_ne_zero_of_hasSig_divisor : ∀ (n : ℕ) (M : Matrix (Fin n) (Fin n) ℂ) (r s : ℕ), HasSig M r s → M.det ≠ 0 := by sorry
