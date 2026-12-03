-- Prove2me | Theorems.hex_92.hex_06.Thm_Formalism_L2_Col_Wts_lamTrue_old
-- name    : Formalism.L2.Col.Wts.lamTrue_old
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T05:31:19.501449+00:00
-- url     : https://prove2.me/theorems/920688ad-87fa-5231-a90d-bfc9130c865e
-- title:
--   Wts: lam True old
-- statement:
--   The Wts construction uses the lam True old property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/BaseLemmas.lean#L496-L510
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/BaseLemmas.lean#L496-L510

import Definitions.hex_44.hex_76.Def_Formalism_LocalToGlobal_Columns_AbelianHostFieldConditions
import Definitions.hex_9f.hex_d8.Def_Formalism_LocalToGlobal_Columns_BaseLemmas
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions
open Formalism.L2.Col.Wts
variable {X : Fields} {Word : Type} {R : Ranks} (W : Wts X Word R)

theorem Formalism.L2.Col.Wts.lamTrue_old (u : Word) {j : ℕ} (hj : j < R.m) (τ : X.Tau) (i : Fin (R.N (j + 1))) (h : i.1 < R.N j) :
    ((W.lamTrue u (j + 1) τ).w i : ℚ) =
      (W.lamTrue u j τ).w ⟨i.1, h⟩ + sExp' R ((W.hc u τ).e ⟨j, hj⟩) (j + 1) - sExp R ((W.hc u τ).e ⟨j, hj⟩) (j + 1) := by sorry
