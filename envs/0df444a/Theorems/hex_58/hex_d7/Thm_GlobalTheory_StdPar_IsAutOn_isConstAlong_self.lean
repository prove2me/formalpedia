-- Prove2me | Theorems.hex_58.hex_d7.Thm_GlobalTheory_StdPar_IsAutOn_isConstAlong_self
-- name    : GlobalTheory.StdPar.IsAutOn.isConstAlong_self
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-05T17:51:04.471734+00:00
-- url     : https://prove2.me/theorems/58d707ae-0b64-5cbc-b0ab-171dece1431a
-- title:
--   Is Aut On: is Const Along self
-- statement:
--   The Is Aut On construction uses the is Const Along self property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/Divisors₂/LanglandsSquareIntegrable.lean#L43-L44
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/Divisors₂/LanglandsSquareIntegrable.lean#L43-L44

import Mathlib
import Definitions.hex_fe.hex_8f.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__IsConstAlongSingleton_e9345436ce1f836b
import Definitions.hex_7c.hex_fc.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__LanglandsSquareIntegrable_df33a606a46bb65f
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField MeasureTheory Matrix Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.AdelicU GlobalTheory.SiegelSet GlobalTheory.UAut GlobalTheory.StdPar
open GlobalTheory GlobalTheory.StdPar
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E} {n : ℕ}
  {J : Matrix (Fin n) (Fin n) E} {r : ℕ} {X Y : Matrix (Fin n) (Fin r) E} {K : Subgroup (GAd σ J)} {φ : GAd σ J → ℂ}

theorem GlobalTheory.StdPar.IsAutOn.isConstAlong_self {S : Finset (Fin r)} (hφ : IsAutOn σ J X Y S K φ) : IsConstAlong σ J X S φ φ := by sorry
