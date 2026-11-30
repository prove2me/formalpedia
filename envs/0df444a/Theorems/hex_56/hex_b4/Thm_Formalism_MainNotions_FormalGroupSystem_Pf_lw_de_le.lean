-- Prove2me | Theorems.hex_56.hex_b4.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_lw_de_le
-- name    : Formalism.MainNotions.FormalGroupSystem.Pf.lw_de_le
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T19:26:59.197624+00:00
-- url     : https://prove2.me/theorems/56b4ff88-c1e8-5f96-881f-a5537b6dddbe
-- title:
--   Pf: lw de le
-- statement:
--   The Pf construction uses the lw de le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ProofLW.lean#L13-L50
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ProofLW.lean#L13-L50

import Definitions.hex_ad.hex_1e.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_StmtNumFEx
import Definitions.hex_93.hex_83.Def_Formalism_SharpRestriction_GrowthBounds_ProofLW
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
open Formalism.BasicNotions Finset
variable {n' k1 : ℕ}

theorem Formalism.MainNotions.FormalGroupSystem.Pf.lw_de_le (p t : ℕ) (TT : Finset (Fin n')) (lam0 : Fin n' → Fin (k1 + 1) → ℤ) (w : ℕ → Fin n' → ℤ) (j : ℕ)
    (hp : 2 ≤ p) (A : ℝ) (NM : ℝ) (hA : 1 ≤ A) (hl : 1 ≤ Real.logb p A) (hN1 : (NN k1 t j : ℝ) ≤ NM)
    (hN0 : (NN k1 t (j - 1) : ℝ) ≤ NM) (hal : ∀ s, (al TT lam0 s : ℝ) ≤ A)
    (hls : ∀ s, (lsz t TT lam0 w j s : ℝ) ≤ A ^ 2) :
    de p t TT lam0 w j ≤ 5 * (n' : ℝ) * NM ^ 2 * Real.logb p A + 4 * (TT.card : ℝ) * Real.logb p A ^ 2 := by sorry
