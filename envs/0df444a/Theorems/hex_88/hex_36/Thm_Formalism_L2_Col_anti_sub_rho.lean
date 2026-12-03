-- Prove2me | Theorems.hex_88.hex_36.Thm_Formalism_L2_Col_anti_sub_rho
-- name    : Formalism.L2.Col.anti_sub_rho
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T05:30:46.310473+00:00
-- url     : https://prove2.me/theorems/8836241a-cc32-592b-82b8-22e282cafe35
-- title:
--   Col: anti sub rho
-- statement:
--   The Col construction uses the anti sub rho property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/BaseLemmas.lean#L29-L49
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/BaseLemmas.lean#L29-L49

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

theorem Formalism.L2.Col.anti_sub_rho {N : ℕ} (x : ℕ → ℚ) (h : ∀ n, n + 1 < N → x (n + 1) + 1 ≤ x n) :
    Antitone (fun i : Fin N => x i.1 - rhoVec N i) := by sorry
