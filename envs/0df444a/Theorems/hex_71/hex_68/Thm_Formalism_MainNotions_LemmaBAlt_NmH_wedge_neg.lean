-- Prove2me | Theorems.hex_71.hex_68.Thm_Formalism_MainNotions_LemmaBAlt_NmH_wedge_neg
-- name    : Formalism.MainNotions.LemmaBAlt.NmH_wedge_neg
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T20:14:36.765387+00:00
-- url     : https://prove2.me/theorems/71681c3c-1e14-5570-a16c-a8893de3a859
-- title:
--   Lemma BAlt: Nm H wedge neg
-- statement:
--   The Lemma BAlt construction uses the Nm H wedge neg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/FrobeniusPaths/NmHContrPos.lean#L59-L65
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/FrobeniusPaths/NmHContrPos.lean#L59-L65

import Definitions.hex_ca.hex_a3.Def_Formalism_SharpRestriction_GrowthBounds_FrobeniusPaths_ColOKOfPath
import Definitions.hex_cb.hex_95.Def_Formalism_SharpRestriction_GrowthBounds_FrobeniusPaths_NmHContrPos
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Finset Formalism.MainNotions.G Formalism.MainNotions.CovariantDegrees
open Formalism Formalism.MainNotions Formalism.MainNotions.LemmaBAlt
variable {r K : ℕ}

theorem Formalism.MainNotions.LemmaBAlt.NmH_wedge_neg {c : ℤ} (hc : ¬ 1 ≤ c) {hP hN : ℕ} {J : Finset (Fin (r + K))} {m : Fin (r + K)}
    (hmr : r ≤ m.val) (H : NmH c hP (J.erase m)) : NmH c hN J := by sorry
