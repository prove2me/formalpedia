-- Prove2me | Theorems.hex_cc.hex_3c.Thm_Formalism_ExponentWindows_G_BR_ex_split
-- name    : Formalism.ExponentWindows.G.BR.ex_split
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T16:34:28.183199+00:00
-- url     : https://prove2.me/theorems/cc3c13b4-14b7-55b7-9cbf-6e46db75390f
-- title:
--   BR: ex split
-- statement:
--   The BR construction uses the ex split property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/DistinguishedUnitIdeals/DistinguishedOrderProofs/Bridge.lean#L230-L241
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/DistinguishedUnitIdeals/DistinguishedOrderProofs/Bridge.lean#L230-L241

import Mathlib
import Definitions.hex_68.hex_8b.Def_Formalism_DistinguishedUnitIdeals_BridgeLevelOf
import Definitions.hex_98.hex_ed.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_Graded
import Definitions.hex_df.hex_bc.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_Partners
import Definitions.hex_3b.hex_31.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_UnivPart
import Definitions.hex_36.hex_7f.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_Bridge
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.ExponentWindows Formalism.ExponentWindows.G
open TensorProduct SlopeTestRemainingChoices PT
open Formalism.ExponentWindows.G.BR
variable {O : Type} [CommRing O] {r : ℕ}

theorem Formalism.ExponentWindows.G.BR.ex_split (π : (Fin r → O) →ₗ[O] (Fin r → O)) (z : Fin r → PowerSeries O) :
    z = ex π z + ex (LinearMap.id - π) z := by sorry
