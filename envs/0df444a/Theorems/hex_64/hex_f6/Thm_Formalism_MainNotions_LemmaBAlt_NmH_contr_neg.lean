-- Prove2me | Theorems.hex_64.hex_f6.Thm_Formalism_MainNotions_LemmaBAlt_NmH_contr_neg
-- name    : Formalism.MainNotions.LemmaBAlt.NmH_contr_neg
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T20:14:33.113494+00:00
-- url     : https://prove2.me/theorems/64f62473-88c6-5e89-8a31-84e18285c8db
-- title:
--   Lemma BAlt: Nm H contr neg
-- statement:
--   The Lemma BAlt construction uses the Nm H contr neg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/FrobeniusPaths/NmHContrPos.lean#L67-L69
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/FrobeniusPaths/NmHContrPos.lean#L67-L69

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

theorem Formalism.MainNotions.LemmaBAlt.NmH_contr_neg {c : ℤ} (hc : ¬ 1 ≤ c) {hP hN : ℕ} {J : Finset (Fin (r + K))} {m : Fin (r + K)}
    (H : NmH c hP (insert m J)) : NmH c hN J := by sorry
