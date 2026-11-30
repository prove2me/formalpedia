-- Prove2me | Theorems.hex_98.hex_8b.Thm_GlobalTheory_FlagFormDeg_vandermonde_at
-- name    : GlobalTheory.FlagFormDeg.vandermonde_at
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T13:01:25.743815+00:00
-- url     : https://prove2.me/theorems/988b64b9-db58-55d4-86e9-10927cb80b13
-- title:
--   Flag Form Deg: vandermonde at
-- statement:
--   The Flag Form Deg construction uses the vandermonde at property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FlagDegreeEqFormDegree.lean#L175-L195
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FlagDegreeEqFormDegree.lean#L175-L195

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
omit [Fintype ι] [DecidableEq ι]

theorem GlobalTheory.FlagFormDeg.vandermonde_at (τ : ι) :
    (∏ a : Fin N, ∏ b ∈ Finset.Ioi a, (X (τ, b) - X (τ, a) : Pol ι N)) =
      (-1) ^ (N * (N - 1) / 2) * ∑ σ : Equiv.Perm (Fin N), C ((Equiv.Perm.sign σ : ℤ) : ℝ) *
        ∏ i : Fin N, X (τ, i) ^ (N - 1 - (σ i : ℕ)) := by sorry
