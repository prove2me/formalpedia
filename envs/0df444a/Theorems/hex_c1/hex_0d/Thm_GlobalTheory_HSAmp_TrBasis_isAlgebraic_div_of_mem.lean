-- Prove2me | Theorems.hex_c1.hex_0d.Thm_GlobalTheory_HSAmp_TrBasis_isAlgebraic_div_of_mem
-- name    : GlobalTheory.HSAmp.TrBasis.isAlgebraic_div_of_mem
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T12:03:05.198629+00:00
-- url     : https://prove2.me/theorems/c10db5bd-6524-5b39-9cfc-5b66bb20b9e5
-- title:
--   Tr Basis: is Algebraic div of mem
-- statement:
--   The Tr Basis construction uses the is Algebraic div of mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TranscendenceBasisSectionTupleQuotients.lean#L12-L19
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TranscendenceBasisSectionTupleQuotients.lean#L12-L19

import Mathlib
import Definitions.hex_46.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsRatioOfWeight
import Definitions.hex_5a.hex_56.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TranscendenceBasisSectionTupleQuotients
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Filter Topology MvPolynomial GlobalTheory.HSAmp
set_option autoImplicit false
open GlobalTheory GlobalTheory.HSAmp GlobalTheory.HSAmp.TrBasis
variable {K : Type} [Field K]

theorem GlobalTheory.HSAmp.TrBasis.isAlgebraic_div_of_mem {s : Set K} {a b : K} (ha : a ∈ Algebra.adjoin ℤ s)
    (hb : b ∈ Algebra.adjoin ℤ s) (hb0 : b ≠ 0) : IsAlgebraic (Algebra.adjoin ℤ s) (a / b) := by sorry
