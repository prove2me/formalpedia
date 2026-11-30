-- Prove2me | Theorems.hex_92.hex_b4.Thm_GlobalTheory_DetSat_ssZ_mem
-- name    : GlobalTheory.DetSat.ssZ_mem
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T22:50:48.916059+00:00
-- url     : https://prove2.me/theorems/92b409da-afa9-5520-9ead-7dca461ab6dd
-- title:
--   Det Sat: ss Z mem
-- statement:
--   The Det Sat construction uses the ss Z mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CuspFormEvaluations/MemNabStdOfDetMulIntegral.lean#L87-L89
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CuspFormEvaluations/MemNabStdOfDetMulIntegral.lean#L87-L89

import Mathlib
import Definitions.hex_6f.hex_95.Def_Development_AbelianVarietyTheory_Definitions_ThetaValues_LetAct
import Definitions.hex_3a.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_MemNabStdOfDetMulIntegral
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField MvPolynomial ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj Formalism.BasicNotions Formalism.L2.DIV GlobalTheory.FrameRead
open scoped Classical
noncomputable section
open GlobalTheory GlobalTheory.DetSat

theorem GlobalTheory.DetSat.ssZ_mem (n : ℕ) (ν : Fin n → ℕ) (m) : ssZ n ν m ∈ Formalism.GradedWeylDivisibility.dualWeyl ℤ n n ν := by sorry
