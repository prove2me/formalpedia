-- Prove2me | Theorems.hex_78.hex_8d.Thm_Formalism_MainNotions_KTwoCosetCount_wl_le
-- name    : Formalism.MainNotions.KTwoCosetCount.wl_le
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T22:39:18.061339+00:00
-- url     : https://prove2.me/theorems/788d3f01-2e7a-5b79-af7f-450e14d1e1b1
-- title:
--   KTwo Coset Count: wl le
-- statement:
--   The KTwo Coset Count construction uses the wl le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/KTwoCosetCount.lean#L71-L86
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/KTwoCosetCount.lean#L71-L86

import Definitions.hex_07.hex_3e.Def_Formalism_SharpRestriction_CuspSpanNormBounds_KTwoMinorIntegrality
import Definitions.hex_72.hex_32.Def_Formalism_SharpRestriction_CuspSpanNormBounds_KTwoCosetCount
import Theorems.hex_83.hex_aa.Thm_Formalism_FrobeniusOrbits_DiscrB_rdE

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.KTwoCosetCount
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.Cnt
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}

theorem Formalism.MainNotions.KTwoCosetCount.wl_le (hrd : 0 < D.host.rdE) {H1 : ℝ} (hH : 0 < H1) (l : ℕ) (x : D.host.E) :
    wl (D := D) H1 l x ≤ ∏ τ : D.what₂.Tau, (max 1 (‖embS D τ x‖ / Rl (D := D) H1 l)) ^ (-(3 : ℝ)) := by sorry
