-- Prove2me | Theorems.hex_bd.hex_5f.Thm_GlobalTheory_SymCocAdd_sum_single_apply
-- name    : GlobalTheory.SymCocAdd.sum_single_apply
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T22:51:06.358001+00:00
-- url     : https://prove2.me/theorems/bd5f8d45-8c79-595b-b695-3e4d93a97658
-- title:
--   Sym Coc Add: sum single apply
-- statement:
--   The Sym Coc Add construction uses the sum single apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SymmetricCocycleAdditiveEqCoboundaryAdd.lean#L114-L119
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SymmetricCocycleAdditiveEqCoboundaryAdd.lean#L114-L119

import Mathlib
import Definitions.hex_d9.hex_7a.Def_Development_AbelianVarietyTheory_Definitions_Divisors_WittOnFalse
import Definitions.hex_a7.hex_46.Def_Development_AbelianVarietyTheory_Definitions_Divisors_FormalCoboundarySmul
import Definitions.hex_fe.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SymmCocycleApplyFinsetSumStatement
import Definitions.hex_5b.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SymmetricCocycleAdditiveEqCoboundaryAdd
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory TensorProduct MvPowerSeries GlobalTheory GlobalTheory.PDiv GlobalTheory.PDivGroup GlobalTheory.Katz
open GlobalTheory GlobalTheory.SymCocAdd
variable {R : Type} [CommRing R] {d : ℕ}

theorem GlobalTheory.SymCocAdd.sum_single_apply {M : Type} [AddCommMonoid M] (s : Finset (Fin d)) (w : Fin d → M) (i : Fin d) :
    (∑ j ∈ s, Pi.single j (w j) : Fin d → M) i = if i ∈ s then w i else 0 := by sorry
