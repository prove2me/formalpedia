-- Prove2me | Theorems.hex_87.hex_7c.Thm_Formalism_ExponentWindows_G_BR_ex_mem
-- name    : Formalism.ExponentWindows.G.BR.ex_mem
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T16:34:27.441334+00:00
-- url     : https://prove2.me/theorems/877c0b76-ddd0-5cb1-9be7-9cceccddbdf2
-- title:
--   BR: ex mem
-- statement:
--   The BR construction uses the ex mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/DistinguishedUnitIdeals/DistinguishedOrderProofs/Bridge.lean#L220-L222
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/DistinguishedUnitIdeals/DistinguishedOrderProofs/Bridge.lean#L220-L222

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

theorem Formalism.ExponentWindows.G.BR.ex_mem (g : (Fin r → O) →ₗ[O] (Fin r → O)) (U : Submodule O (Fin r → O)) (h : ∀ v, g v ∈ U)
    (z : Fin r → PowerSeries O) : ex g z ∈ ext U := by sorry
