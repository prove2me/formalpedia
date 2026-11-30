-- Prove2me | Theorems.hex_b0.hex_96.Thm_GlobalTheory_FlagFormDeg_volExp_eq
-- name    : GlobalTheory.FlagFormDeg.volExp_eq
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T13:01:40.278129+00:00
-- url     : https://prove2.me/theorems/b09661cd-7602-4809-9ffe-0e5c0743e8ec
-- title:
--   Flag Form Deg: vol Exp eq
-- statement:
--   The Flag Form Deg construction uses the vol Exp eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FlagDegreeEqFormDegree.lean#L166-L168
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FlagDegreeEqFormDegree.lean#L166-L168

import Mathlib
import Definitions.hex_b1.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SuperFact
import Definitions.hex_ee.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagDegreeEqFormDegree
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial GlobalTheory.FlagPoly GlobalTheory.FlagForm Formalism.DegreeFormula
open GlobalTheory GlobalTheory.FlagFormDeg
variable {ι : Type} [Fintype ι] [DecidableEq ι] {N : ℕ}

theorem GlobalTheory.FlagFormDeg.volExp_eq : (volExp : (ι × Fin N × Fin N) →₀ ℕ) = ∑ e ∈ pairs ι N, Finsupp.single e 1 := by sorry
