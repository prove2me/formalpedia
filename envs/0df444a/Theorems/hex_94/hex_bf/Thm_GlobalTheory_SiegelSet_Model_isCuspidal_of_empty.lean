-- Prove2me | Theorems.hex_94.hex_bf.Thm_GlobalTheory_SiegelSet_Model_isCuspidal_of_empty
-- name    : GlobalTheory.SiegelSet.Model.isCuspidal_of_empty
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T11:13:53.191661+00:00
-- url     : https://prove2.me/theorems/94bff0ad-e022-5171-aa9b-cdc0ee4800e7
-- title:
--   Model: is Cuspidal of empty
-- statement:
--   The Model construction uses the is Cuspidal of empty property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/Divisors₂/ExistsCuspidalNeZero.lean#L31-L38
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/Divisors₂/ExistsCuspidalNeZero.lean#L31-L38

import Mathlib
import Definitions.hex_17.hex_9d.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__IsSmoothModerateOfIsAutFunSm_10e9c0855567bdca
import Definitions.hex_b2.hex_67.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ExistsCuspidalNeZero_8aff89994d7c1409
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField MeasureTheory Matrix Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.AdelicU
open Formalism.UG (cT)
open GlobalTheory.Orb (archMat)
open scoped TensorProduct NNReal ENNReal Pointwise
open GlobalTheory GlobalTheory.SiegelSet GlobalTheory.SiegelSet.Model
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  {σ : E →ₐ[F] E} {n : ℕ} {J : Matrix (Fin n) (Fin n) E} {r : ℕ}

theorem GlobalTheory.SiegelSet.Model.isCuspidal_of_empty {X Y : Matrix (Fin n) (Fin 0) E} (hW : IsWittFrame σ J X Y) (φ : GAd σ J → ℂ) :
    IsCuspidal σ J φ := by sorry
