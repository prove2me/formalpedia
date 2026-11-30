-- Prove2me | Theorems.hex_c7.hex_06.Thm_GlobalTheory_GLm_MirSum_inR_one_iff
-- name    : GlobalTheory.GLm.MirSum.inR_one_iff
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T23:42:12.50622+00:00
-- url     : https://prove2.me/theorems/c706e2e3-e15c-5df4-b68b-bff54f81f619
-- title:
--   Mir Sum: in R one iff
-- statement:
--   The Mir Sum construction uses the in R one iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/MirabolicConjInvariantEqSumInducedDerivatives.lean#L66-L69
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/MirabolicConjInvariantEqSumInducedDerivatives.lean#L66-L69

import Mathlib
import Definitions.hex_74.hex_31.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_IsMirClass
import Definitions.hex_00.hex_19.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MirabolicFunctionEqInducedDerivativeAddTailStatement
import Definitions.hex_c0.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MirabolicInductionPhiPlusInductionFromBlockUniStatement
import Definitions.hex_da.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_DerTailStatement
import Definitions.hex_e1.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsMirabolicConjInvariantTwistedTailMeanFunStatement
import Definitions.hex_07.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MirabolicConjInvariantEqSumInducedDerivatives
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial Formalism.MainNotions.ArithmeticCylinders GlobalTheory.GLq GlobalTheory.GLm
open scoped Classical
open GlobalTheory GlobalTheory.GLm GlobalTheory.GLm.MirSum
variable {g : ℕ} [Fact g.Prime]

theorem GlobalTheory.GLm.MirSum.inR_one_iff (p : Gn g 1) : InR 0 (p : Mt g 1) ↔ p = 1 := by sorry
