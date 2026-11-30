-- Prove2me | Theorems.hex_89.hex_81.Thm_GlobalTheory_FlagPoly_shF_totF_pSum_mul
-- name    : GlobalTheory.FlagPoly.shF_totF_pSum_mul
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T10:35:33.397076+00:00
-- url     : https://prove2.me/theorems/8981ed3f-2f6e-4a31-a28b-e8439ef12c9d
-- title:
--   Flag Poly: sh F tot F p Sum mul
-- statement:
--   The Flag Poly construction uses the sh F tot F p Sum mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ShiftFunctionalPowerSum.lean#L51-L65
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ShiftFunctionalPowerSum.lean#L51-L65

import Mathlib
import Definitions.hex_d7.hex_bf.Def_Formalism_DegreeFormula_PointDegree_PowSum
import Definitions.hex_c9.hex_07.Def_Formalism_DegreeFormula_PointDegree_PermExpInj
import Definitions.hex_ca.hex_b0.Def_Development_AbelianVarietyTheory_Definitions_Foundations_CurveCl
import Definitions.hex_6c.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ShiftFunctionalPowerSum
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Formalism.DegreeFormula GlobalTheory.FlagPoly
open GlobalTheory GlobalTheory.FlagPoly
variable {ι : Type} [Fintype ι] [DecidableEq ι] {N : ℕ}

theorem GlobalTheory.FlagPoly.shF_totF_pSum_mul : ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (N : ℕ) (j k : ℕ) (Q : Pol ι N) (τ σ : ι), 1 ≤ k → shF j τ (pSum σ k * Q) = (if τ = σ then (k : ℝ) * degFl ι N (pLow j τ (k - 1) * Q) else 0) ∧ totF τ (pSum σ k * Q) = (if τ = σ ∧ k = 1 then (N : ℝ) * degFl ι N Q else 0) := by sorry
