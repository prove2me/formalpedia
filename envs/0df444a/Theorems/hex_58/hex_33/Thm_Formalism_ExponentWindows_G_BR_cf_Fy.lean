-- Prove2me | Theorems.hex_58.hex_33.Thm_Formalism_ExponentWindows_G_BR_cf_Fy
-- name    : Formalism.ExponentWindows.G.BR.cf_Fy
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T11:35:21.702909+00:00
-- url     : https://prove2.me/theorems/58339469-4abc-546c-8d1b-ee635fa8beda
-- title:
--   BR: cf Fy
-- statement:
--   The BR construction uses the cf Fy property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/DistinguishedUnitIdeals/DistinguishedOrderProofs/Bridge.lean#L106-L111
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/DistinguishedUnitIdeals/DistinguishedOrderProofs/Bridge.lean#L106-L111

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

theorem Formalism.ExponentWindows.G.BR.cf_Fy (x : Fin r → PowerSeries Ks) (i : ℤ) :
    cf (Fy LL lam x) i =
      ∑ k, (HahnSeries.ofPowerSeries ℤ Ks (x k)).coeff i • ((1 : Ks) ⊗ₜ[LL] lam k) := by sorry
