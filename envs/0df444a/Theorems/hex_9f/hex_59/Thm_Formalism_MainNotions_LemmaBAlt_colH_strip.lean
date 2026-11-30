-- Prove2me | Theorems.hex_9f.hex_59.Thm_Formalism_MainNotions_LemmaBAlt_colH_strip
-- name    : Formalism.MainNotions.LemmaBAlt.colH_strip
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T12:52:23.748498+00:00
-- url     : https://prove2.me/theorems/9f59f044-f123-546e-8267-6cc8193e068b
-- title:
--   Lemma BAlt: col H strip
-- statement:
--   The Lemma BAlt construction uses the col H strip property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/FrobeniusPaths/ColOKOfPath.lean#L11-L42
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/FrobeniusPaths/ColOKOfPath.lean#L11-L42

import Definitions.hex_2d.hex_5b.Def_Formalism_SharpRestriction_GrowthBounds_FrobeniusPaths_LiftedColumnCongruence
import Definitions.hex_ca.hex_a3.Def_Formalism_SharpRestriction_GrowthBounds_FrobeniusPaths_ColOKOfPath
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

theorem Formalism.MainNotions.LemmaBAlt.colH_strip {n : ℕ} (nu mu' : Fin n → ℤ) (b : ℕ) (h : HStrip nu mu' b) (c : ℤ) :
    colH nu c ≤ colH mu' c ∧ colH mu' c ≤ colH nu c + 1 := by sorry
