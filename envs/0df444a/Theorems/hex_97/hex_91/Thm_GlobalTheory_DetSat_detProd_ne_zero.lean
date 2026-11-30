-- Prove2me | Theorems.hex_97.hex_91.Thm_GlobalTheory_DetSat_detProd_ne_zero
-- name    : GlobalTheory.DetSat.detProd_ne_zero
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T22:50:44.930603+00:00
-- url     : https://prove2.me/theorems/97915bd8-d740-5d7b-8a98-a57987ef3a6e
-- title:
--   Det Sat: det Prod ne zero
-- statement:
--   The Det Sat construction uses the det Prod ne zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CuspFormEvaluations/MemNabStdOfDetMulIntegral.lean#L128-L137
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CuspFormEvaluations/MemNabStdOfDetMulIntegral.lean#L128-L137

import Mathlib
import Definitions.hex_6f.hex_95.Def_Development_AbelianVarietyTheory_Definitions_ThetaValues_LetAct
import Definitions.hex_3a.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_MemNabStdOfDetMulIntegral
import Theorems.hex_ed.hex_f1.Thm_Formalism_GradedWeylDivisibility_CoeffHom_gen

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
variable {Ix : Type} [Fintype Ix] {n : ℕ}

theorem GlobalTheory.DetSat.detProd_ne_zero (k : Type) [Field k] (e : Ix → ℕ) : (∏ t, (gen k n t).det ^ e t) ≠ 0 := by sorry
