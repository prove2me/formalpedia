-- Prove2me | Theorems.hex_58.hex_db.Thm_Formalism_L2_GlobalTheoryTheory_TraceIntegrality_Cc_between_finite_card
-- name    : Formalism.L2.GlobalTheoryTheory.TraceIntegrality.Cc.between_finite_card
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-30T16:05:24.678739+00:00
-- url     : https://prove2.me/theorems/58dbe030-cfe0-5450-8d14-4378189bb83d
-- title:
--   Cc: between finite card
-- statement:
--   The Cc construction uses the between finite card property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL4/PCoordQ.lean#L81-L140
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL4/PCoordQ.lean#L81-L140

import Definitions.hex_32.hex_2c.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_CTEqConjTranspose
import Definitions.hex_67.hex_cc.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_PFrGen
import Definitions.hex_52.hex_93.Def_Formalism_GL3MeanSquares_HookFormulaTorsion_HadamardUnitDiagonalDetLeOne
import Definitions.hex_7a.hex_a1.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_PCoordQ
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Matrix
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.TraceIntegrality Formalism.L2.GlobalTheoryTheory.TraceIntegrality.Cc
variable {E : Type} [Field E] [NumberField E]

theorem Formalism.L2.GlobalTheoryTheory.TraceIntegrality.Cc.between_finite_card {n : ℕ} (Gm : Matrix (Fin n) (Fin n) (𝓞 E))
    (hdet : (Gm.map ((↑) : 𝓞 E → E)).det ≠ 0) :
    (Between (Gm.map ((↑) : 𝓞 E → E))).Finite ∧
    (Between (Gm.map ((↑) : 𝓞 E → E))).ncard ≤ (Algebra.norm ℤ Gm.det).natAbs ^ n := by sorry
