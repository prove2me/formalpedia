-- Prove2me | Theorems.hex_c9.hex_3b.Thm_Formalism_ExponentWindows_G_BR_Fy_const
-- name    : Formalism.ExponentWindows.G.BR.Fy_const
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T11:35:25.496865+00:00
-- url     : https://prove2.me/theorems/c93b180a-28c1-5a92-8a81-76bcee554201
-- title:
--   BR: Fy const
-- statement:
--   The BR construction uses the Fy const property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/DistinguishedUnitIdeals/DistinguishedOrderProofs/Bridge.lean#L141-L159
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/DistinguishedUnitIdeals/DistinguishedOrderProofs/Bridge.lean#L141-L159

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
variable {LL Ks D : Type} [Field LL] [CommRing Ks] [Algebra LL Ks] [AddCommGroup D] [Module LL D]
variable {r : ℕ} (lam : Fin r → D)

theorem Formalism.ExponentWindows.G.BR.Fy_const (v : Fin r → LL) :
    Fy LL lam (fun k => PowerSeries.C (algebraMap LL Ks (v k))) = cstD Ks (∑ k, v k • lam k) := by sorry
