-- Prove2me | Theorems.hex_7e.hex_c0.Thm_GlobalTheory_StdPar_isClosed_trivOn
-- name    : GlobalTheory.StdPar.isClosed_trivOn
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T21:01:38.830794+00:00
-- url     : https://prove2.me/theorems/7ec0be40-d7a4-533e-a871-d21a2c762f54
-- title:
--   Std Par: is Closed triv On
-- statement:
--   The Std Par construction uses the is Closed triv On property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/Divisors₂/IsConstAlongSingleton.lean#L354-L367
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/Divisors₂/IsConstAlongSingleton.lean#L354-L367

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

theorem GlobalTheory.StdPar.isClosed_trivOn {A B : Submodule (AF F ⊗[F] E) (Fin n → AF F ⊗[F] E)} (hA : IsClosed (A : Set (Fin n → AF F ⊗[F] E))) :
    IsClosed (trivOn σ J A B : Set (GAd σ J)) := by sorry
