-- Prove2me | Theorems.hex_5d.hex_14.Thm_GlobalTheory_StdPar_isConstAlong_singleton
-- name    : GlobalTheory.StdPar.isConstAlong_singleton
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T21:01:06.415481+00:00
-- url     : https://prove2.me/theorems/5d148193-9411-596b-93d7-8e699e459709
-- title:
--   Std Par: is Const Along singleton
-- statement:
--   The Std Par construction uses the is Const Along singleton property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/Divisors₂/IsConstAlongSingleton.lean#L307-L311
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/Divisors₂/IsConstAlongSingleton.lean#L307-L311

import Mathlib
import Definitions.hex_54.hex_df.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsSquareIntegrableIffMemL2
import Definitions.hex_fe.hex_8f.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__IsConstAlongSingleton_e9345436ce1f836b
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField MeasureTheory Matrix Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.AdelicU GlobalTheory.SiegelSet GlobalTheory.UAut
open Formalism.UG (cT)
open GlobalTheory.Doubling (absE)
open scoped TensorProduct NNReal ComplexConjugate
open GlobalTheory GlobalTheory.StdPar
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  (σ : E →ₐ[F] E) {n : ℕ} (J : Matrix (Fin n) (Fin n) E) {r : ℕ}
variable (X Y : Matrix (Fin n) (Fin r) E) (S : Finset (Fin r))
variable {σ J X Y}

theorem GlobalTheory.StdPar.isConstAlong_singleton (hW : IsWittFrame σ J X Y) (k : Fin r) {φ c : GAd σ J → ℂ} :
    IsConstAlong σ J X {k} φ c ↔ IsConstTerm σ J (initCols X k) φ c := by sorry
