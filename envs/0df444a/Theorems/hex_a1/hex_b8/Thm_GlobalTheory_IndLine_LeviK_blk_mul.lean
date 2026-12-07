-- Prove2me | Theorems.hex_a1.hex_b8.Thm_GlobalTheory_IndLine_LeviK_blk_mul
-- name    : GlobalTheory.IndLine.LeviK.blk_mul
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T01:38:57.212487+00:00
-- url     : https://prove2.me/theorems/a1b88572-7750-5da1-85dd-4feba620b3ff
-- title:
--   Levi K: blk mul
-- statement:
--   The Levi K construction uses the blk mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LeviCompactOpenLift.lean#L42-L51
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LeviCompactOpenLift.lean#L42-L51

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_8d.hex_43.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OneMemKAtAlt
import Definitions.hex_8f.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LeviCompactOpenLift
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
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.IndLine
open GlobalTheory.Doubling (absE)
noncomputable section
open GlobalTheory GlobalTheory.IndLine GlobalTheory.IndLine.LeviK

theorem GlobalTheory.IndLine.LeviK.blk_mul {R : Type} [CommRing R] {a b : ℕ} (ι : Matrix (Fin a) (Fin b) R) (Q : Matrix (Fin b) (Fin a) R)
    (hQ : Q * ι = 1) (k k' : Matrix (Fin b) (Fin b) R) (h : k * k' = 1) :
    (1 + ι * (k - 1) * Q) * (1 + ι * (k' - 1) * Q) = 1 := by sorry
