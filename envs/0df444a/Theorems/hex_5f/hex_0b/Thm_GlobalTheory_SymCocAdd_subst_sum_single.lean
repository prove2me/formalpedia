-- Prove2me | Theorems.hex_5f.hex_0b.Thm_GlobalTheory_SymCocAdd_subst_sum_single
-- name    : GlobalTheory.SymCocAdd.subst_sum_single
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T22:50:40.985514+00:00
-- url     : https://prove2.me/theorems/5f0b6c6d-28a3-5c55-a7bd-1a5750987dc5
-- title:
--   Sym Coc Add: subst sum single
-- statement:
--   The Sym Coc Add construction uses the subst sum single property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SymmetricCocycleAdditiveEqCoboundaryAdd.lean#L121-L130
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SymmetricCocycleAdditiveEqCoboundaryAdd.lean#L121-L130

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

theorem GlobalTheory.SymCocAdd.subst_sum_single {τ : Type} {a : Fin d → MvPowerSeries τ R} (ha : ∀ t, constantCoeff (a t) = 0)
    (s : Finset (Fin d)) :
    (fun i => subst a ((∑ j ∈ s, Pi.single j (X j) : Fin d → MvPowerSeries (Fin d) R) i)) =
      ∑ j ∈ s, Pi.single j (a j) := by sorry
