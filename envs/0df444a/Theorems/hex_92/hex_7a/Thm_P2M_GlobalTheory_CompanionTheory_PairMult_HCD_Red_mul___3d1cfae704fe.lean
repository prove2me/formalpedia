-- Prove2me | Theorems.hex_92.hex_7a.Thm_P2M_GlobalTheory_CompanionTheory_PairMult_HCD_Red_mul___3d1cfae704fe
-- name    : P2M_GlobalTheory_CompanionTheory_PairMult_HCD_Red_mul___3d1cfae704fe
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T08:04:33.885487+00:00
-- url     : https://prove2.me/theorems/927abf18-44a0-55f1-ac01-dbaf84e053b3
-- title:
--   P2 M Global Theory Companion Theory Pair Mult HCD Red mul   3d1cfae704fe: P2 M Global Theory Companion Theory Pair Mult HCD Red mul   3d1cfae704fe
-- statement:
--   The P2 M Global Theory Companion Theory Pair Mult HCD Red mul   3d1cfae704fe construction uses the P2 M Global Theory Companion Theory Pair Mult HCD Red mul   3d1cfae704fe property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/EvaluationGenerator.lean#L388-L397
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/EvaluationGenerator.lean#L388-L397

import Mathlib
import Definitions.hex_35.hex_11.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_InjectiveWedgeHighestCoefficient
import Definitions.hex_c7.hex_e7.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_EvaluationGenerator
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.PairMult GlobalTheory.CompanionTheory.PairMult.HCD
open Formalism.REAL (GlRel)
open CompanionTheory.D.LK (Pos)
variable {n : ℕ}
variable {lev : Fin n → ℕ}

theorem P2M_GlobalTheory_CompanionTheory_PairMult_HCD_Red_mul___3d1cfae704fe (hm : Monotone lev) {a : FreeAlgebra ℂ (Bool × Fin n × Fin n)} (h : Red lev a)
    (p : Bool × Fin n × Fin n) : Red lev (a * FreeAlgebra.ι ℂ p) := by sorry

alias «GlobalTheory».«CompanionTheory».«PairMult».«HCD».«Red».«mul_ι» := P2M_GlobalTheory_CompanionTheory_PairMult_HCD_Red_mul___3d1cfae704fe
