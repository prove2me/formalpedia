-- Prove2me | Theorems.hex_53.hex_3a.Thm_GlobalTheory_QFam_SzSum_sz_int
-- name    : GlobalTheory.QFam.SzSum.sz_int
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T23:14:26.001537+00:00
-- url     : https://prove2.me/theorems/533ac638-db61-58b7-b1dc-2b58314259c0
-- title:
--   Sz Sum: sz int
-- statement:
--   The Sz Sum construction uses the sz int property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AlgebraicValuationAtLeastAtEmbeddingRingOps.lean#L56-L60
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AlgebraicValuationAtLeastAtEmbeddingRingOps.lean#L56-L60

import Mathlib
import Definitions.hex_74.hex_a0.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HasQIff
import Definitions.hex_6f.hex_69.Def_Development_AbelianVarietyTheory_Definitions_Divisors_TorsTransport
import Definitions.hex_7b.hex_33.Def_ReciprocityTheory_ReductiveGroups_UnramifiedIntegrals_ModQPrin
import Definitions.hex_ee.hex_96.Def_ReciprocityTheory_ReductiveGroups_UnramifiedIntegrals_ModJTau
import Definitions.hex_94.hex_47.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AlgebraicValuationAtLeastAtEmbeddingRingOps
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped UpperHalfPlane MatrixGroups ModularForm Manifold BigOperators
open GlobalTheory.QFam
open ReciprocityTheory.ChartRestriction.L1 (DD jT IsMF IsTauOf)
open ModularForm (E₄ E₆)
open GlobalTheory.LatVal (Sz)
open GlobalTheory.CMVal (latDisc)
open GlobalTheory GlobalTheory.QFam GlobalTheory.QFam.SzSum
variable {l : ℕ} [hl : Fact l.Prime] {lam : algebraicClosure ℚ ℂ →+* ℂ_[l]}

theorem GlobalTheory.QFam.SzSum.sz_int (n : ℤ) : Sz l lam 0 (n : ℂ) := by sorry
