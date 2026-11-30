-- Prove2me | Theorems.hex_8b.hex_c2.Thm_GlobalTheory_UPel_HT_charpoly_eq_pow_of_aeval_irreducible
-- name    : GlobalTheory.UPel.HT.charpoly_eq_pow_of_aeval_irreducible
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T22:37:10.619606+00:00
-- url     : https://prove2.me/theorems/8bc22525-839d-5683-a614-e0634689a31a
-- title:
--   HT: charpoly eq pow of aeval irreducible
-- statement:
--   The HT construction uses the charpoly eq pow of aeval irreducible property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CharpolyLaEqPow.lean#L10-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CharpolyLaEqPow.lean#L10-L22

import Mathlib
import Definitions.hex_02.hex_79.Def_Development_AbelianVarietyTheory_Definitions_Divisors_NotCompactOfMEqOne
import Definitions.hex_49.hex_83.Def_ReciprocityTheory_ReductiveGroups_Lattices_LatUnrCharA
import Definitions.hex_7c.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CharpolyDvdPowOfAevalEqZero
import Definitions.hex_d4.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CharpolyLaEqPow
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Polynomial
open GlobalTheory GlobalTheory.UPel GlobalTheory.UPel.HT

theorem GlobalTheory.UPel.HT.charpoly_eq_pow_of_aeval_irreducible {M : Type*} [AddCommGroup M] [Module.Free ℤ M] [Module.Finite ℤ M]
    (f : Module.End ℤ M) (μ : ℤ[X]) (hm : μ.Monic) (hi : Irreducible μ) (h : aeval f μ = 0) :
    ∃ s : ℕ, f.charpoly = μ ^ s := by sorry
