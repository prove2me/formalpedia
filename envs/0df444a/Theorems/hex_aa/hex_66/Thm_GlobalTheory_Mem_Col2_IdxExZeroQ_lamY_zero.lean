-- Prove2me | Theorems.hex_aa.hex_66.Thm_GlobalTheory_Mem_Col2_IdxExZeroQ_lamY_zero
-- name    : GlobalTheory.Mem.Col2.IdxExZeroQ.lamY_zero
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T16:23:02.115313+00:00
-- url     : https://prove2.me/theorems/aa66efba-d7c9-50df-b72d-480d5768d9d6
-- title:
--   Idx Ex Zero Q: lam Y zero
-- statement:
--   The Idx Ex Zero Q construction uses the lam Y zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/LevelStepZeroAtTwistPrimeFull.lean#L19-L20
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/LevelStepZeroAtTwistPrimeFull.lean#L19-L20

import Mathlib
import Definitions.hex_8c.hex_51.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsAdmissibleIntegralBasisChangeOne
import Definitions.hex_ab.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LevelStepZeroAtTwistPrimeFull
import Theorems.hex_c1.hex_b7.Thm_GlobalTheory_LastSteps_lamY_zero

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.Col Formalism.L2.DIV GlobalTheory.QNormal GlobalTheory.Mem.Col2.IdxEx
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.Col2 GlobalTheory.Mem.Col2.IdxExZeroQ
variable {E : Type} [Field E] [NumberField E] [StarRing E] {P : HeightOneSpectrum (𝓞 E)}

theorem GlobalTheory.Mem.Col2.IdxExZeroQ.lamY_zero (q n c : ℕ) : LocE.lamY P q n c 0 = stdAt E (n + c) P := by sorry
