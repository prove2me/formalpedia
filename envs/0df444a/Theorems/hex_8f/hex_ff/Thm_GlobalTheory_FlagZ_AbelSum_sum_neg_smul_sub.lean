-- Prove2me | Theorems.hex_8f.hex_ff.Thm_GlobalTheory_FlagZ_AbelSum_sum_neg_smul_sub
-- name    : GlobalTheory.FlagZ.AbelSum.sum_neg_smul_sub
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-05T18:54:15.197932+00:00
-- url     : https://prove2.me/theorems/8fff7864-0f79-5878-97fc-3a5866adc9e4
-- title:
--   Abel Sum: sum neg smul sub
-- statement:
--   The Abel Sum construction uses the sum neg smul sub property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/WeightLineClassFlagDeterminantExpansion.lean#L13-L62
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/WeightLineClassFlagDeterminantExpansion.lean#L13-L62

import Mathlib
import Definitions.hex_24.hex_9e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_NormSqColGrLineOfOrthogonal
import Definitions.hex_ab.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NontrivialIsomClassInt
import Definitions.hex_0a.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AbelExpNonneg
import Definitions.hex_9f.hex_86.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeightLineClassFlagDeterminantExpansion
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.FlagZ GlobalTheory.ArInt Formalism.DegreeFormula GlobalTheory.Cartier
noncomputable section
open GlobalTheory GlobalTheory.FlagZ GlobalTheory.FlagZ.AbelSum

theorem GlobalTheory.FlagZ.AbelSum.sum_neg_smul_sub {G : Type*} [AddCommGroup G] (N : ℕ) (lam : Fin N → ℤ) (F : Fin (N + 1) → G) :
    ∑ i : Fin N, (-lam i) • (F i.castSucc - F i.succ) =
      ∑ l : Fin (N + 1), (if h : 0 < (l : ℕ) ∧ (l : ℕ) < N then lam ⟨(l : ℕ) - 1, by omega⟩ - lam ⟨l, h.2⟩ else 0) • F l +
        ((if h : 0 < N then -lam ⟨0, h⟩ else 0) • F 0 +
          (if h : 0 < N then lam ⟨N - 1, by omega⟩ else 0) • F (Fin.last N)) := by sorry
