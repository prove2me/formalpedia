-- Prove2me | Theorems.hex_6a.hex_97.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_ea_sumEven
-- name    : Formalism.MainNotions.FormalGroupSystem.Pf.ea_sumEven
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T21:39:12.116197+00:00
-- url     : https://prove2.me/theorems/6a97d796-4038-509d-b76e-1f7a899e4190
-- title:
--   Pf: ea sum Even
-- statement:
--   The Pf construction uses the ea sum Even property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/MultisetValuation/GainOfCapacityLoss.lean#L226-L248
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/MultisetValuation/GainOfCapacityLoss.lean#L226-L248

import Definitions.hex_dd.hex_ff.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_EaGeCOfNorm
import Definitions.hex_96.hex_d5.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_GainOfCapacityLoss
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.FormalGroupSystem Formalism.MainNotions.FormalGroupSystem.Pf
open Formalism.MainNotions.G Formalism.BasicNotions Finset
variable {n' k1 : ℕ} {p t m c r : ℕ} {TT : Finset (Fin n')} {a b : Fin n' → ℤ}
  {lam0 : Fin n' → Fin (k1 + 1) → ℤ} {w : ℕ → Fin n' → ℤ} {ν : ℕ} [NeZero ν] (hn : n' = 2 * ν)
variable (h : Std p n' k1 t m c r TT a b lam0 w) {J : ℕ} (hJ1 : 1 ≤ J) (hJ : J ≤ m)
include h hJ1 hJ

theorem Formalism.MainNotions.FormalGroupSystem.Pf.ea_sumEven :
    ∑ s ∈ ea_tT hn TT \ Formalism.InvariantFactorPaths.G7.oddT (ea_tT hn TT),
      (Formalism.InvariantFactorPaths.G7.alG (ea_tT hn TT) (ea_cN hn t lam0 w J) (ea_hT hn t lam0 w J) s : ℝ) =
      ((∑ s ∈ TT.filter (fun s => ¬ IsOddPos s), al TT lam0 s : ℤ) : ℝ) := by sorry
