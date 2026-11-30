-- Prove2me | Theorems.hex_8f.hex_ec.Thm_GlobalTheory_TailBound_abs_kap_chLie_le
-- name    : GlobalTheory.TailBound.abs_kap_chLie_le
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T08:08:16.080267+00:00
-- url     : https://prove2.me/theorems/8fec035a-84ae-5266-a3ba-28ef957d8718
-- title:
--   Tail Bound: abs kap ch Lie le
-- statement:
--   The Tail Bound construction uses the abs kap ch Lie le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsConstantDivisorBound.lean#L116-L149
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsConstantDivisorBound.lean#L116-L149

import Mathlib
import Definitions.hex_33.hex_a2.Def_Formalism_SharpRestriction_Divisibility_WeightThresholdDefs
import Definitions.hex_d7.hex_bf.Def_Formalism_DegreeFormula_PointDegree_PowSum
import Definitions.hex_23.hex_5a.Def_Development_AbelianVarietyTheory_Definitions_Foundations_AltCoeffRho
import Definitions.hex_79.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KappaHookBoundStatement
import Definitions.hex_0b.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SumLogDivSqPrimesTail
import Definitions.hex_e5.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsConstantDivisorBound
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Finset GlobalTheory.FlagHook Formalism.BasicNotions Formalism.BasicNotions.DV Formalism.DegreeFormula Formalism.MainNotions.WeightThresholdDefs
open GlobalTheory GlobalTheory.TailBound
open Classical
variable {D : D7} (Y : ShimX D.what₂.Tau)

theorem GlobalTheory.TailBound.abs_kap_chLie_le (u : D.what₂.Tau → Fin Y.N → ℝ) (k m : ℕ) (hm : 1 ≤ m) (σ : EmbC D)
    (Q : MvPolynomial (D.what₂.Tau × Fin Y.N) ℝ) (M : ℝ)
    (hM : ∀ τ' i, inSmall Y i → |kap u k (X (τ', i) ^ m) Q| ≤ M) :
    (m.factorial : ℝ) * |kap u k (chLie Y.j m σ) Q| ≤ jS Y * M := by sorry
