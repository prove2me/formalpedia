-- Prove2me | Theorems.hex_63.hex_e7.Thm_GlobalTheory_JointHarm_FMul_blk_mul
-- name    : GlobalTheory.JointHarm.FMul.blk_mul
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T11:46:36.90731+00:00
-- url     : https://prove2.me/theorems/63e79cb1-1160-524c-a24c-52feea9a73aa
-- title:
--   FMul: blk mul
-- statement:
--   The FMul construction uses the blk mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/FockPolynomialActionOneMulAdjoint.lean#L131-L139
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/FockPolynomialActionOneMulAdjoint.lean#L131-L139

import Mathlib
import Definitions.hex_9e.hex_f2.Def_Formalism_LocalToGlobal_IndefiniteReal_ConcretePkgSpec
import Definitions.hex_24.hex_b6.Def_Formalism_LocalRingCardinality_DataExtra
import Definitions.hex_a7.hex_dc.Def_Formalism_LocalRingCardinality_DataTies
import Definitions.hex_eb.hex_bc.Def_Formalism_LocalToGlobal_Divisibility_CoefModLemmas
import Definitions.hex_a7.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsHolRepOfIsTau
import Definitions.hex_6e.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FockPolynomialActionOneMulAdjoint
import Theorems.hex_3a.hex_23.Thm_Formalism_DivisionValues_W5_blk

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.JointHarm GlobalTheory.JointHarm.FMul
open MvPolynomial Matrix Formalism.L2.DIV
variable {m n : ℕ}

theorem GlobalTheory.JointHarm.FMul.blk_mul {J k : Matrix (Fin m) (Fin m) ℂ} (hJ : J * J = 1) (hk : k * J = J * k)
    (k' : Matrix (Fin m) (Fin m) ℂ) : blk J (k * k') = blk J k * blk J k' := by sorry
