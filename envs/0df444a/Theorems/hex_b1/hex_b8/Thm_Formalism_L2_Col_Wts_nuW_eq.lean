-- Prove2me | Theorems.hex_b1.hex_b8.Thm_Formalism_L2_Col_Wts_nuW_eq
-- name    : Formalism.L2.Col.Wts.nuW_eq
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T05:31:14.436487+00:00
-- url     : https://prove2.me/theorems/b1b82478-e72c-50f0-8f64-e4f05d61ec39
-- title:
--   Wts: nu W eq
-- statement:
--   The Wts construction uses the nu W eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/BaseLemmas.lean#L532-L541
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/BaseLemmas.lean#L532-L541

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

theorem Formalism.L2.Col.Wts.nuW_eq (u : Word) {j : ℕ} (hj : j < R.m) (τ : X.Tau) (i : Fin (R.N j)) :
    ((W.nuW u (j + 1) τ).w i : ℚ) = (W.lamN u j τ).w i + wG R ((W.hc u τ).e ⟨j, hj⟩) (j + 1) := by sorry
