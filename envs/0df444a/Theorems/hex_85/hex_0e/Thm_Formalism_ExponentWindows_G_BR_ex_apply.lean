-- Prove2me | Theorems.hex_85.hex_0e.Thm_Formalism_ExponentWindows_G_BR_ex_apply
-- name    : Formalism.ExponentWindows.G.BR.ex_apply
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T11:34:09.48278+00:00
-- url     : https://prove2.me/theorems/850e7df2-8da5-5f84-9616-98f613ed3281
-- title:
--   BR: ex apply
-- statement:
--   The BR construction uses the ex apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/DistinguishedUnitIdeals/DistinguishedOrderProofs/Bridge.lean#L224-L228
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/DistinguishedUnitIdeals/DistinguishedOrderProofs/Bridge.lean#L224-L228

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

theorem Formalism.ExponentWindows.G.BR.ex_apply (g : (Fin r → O) →ₗ[O] (Fin r → O)) (z : Fin r → PowerSeries O) (l : Fin r) :
    ex g z l = ∑ k, z k * PowerSeries.C (g (sv O k) l) := by sorry
