-- Prove2me | Theorems.hex_8b.hex_f6.Thm_Formalism_ExponentWindows_G_BR_cf_Fy_nat
-- name    : Formalism.ExponentWindows.G.BR.cf_Fy_nat
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T11:35:22.104102+00:00
-- url     : https://prove2.me/theorems/8bf6d46d-7697-5d51-b6e0-e6318d7a166f
-- title:
--   BR: cf Fy nat
-- statement:
--   The BR construction uses the cf Fy nat property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/DistinguishedUnitIdeals/DistinguishedOrderProofs/Bridge.lean#L113-L116
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/DistinguishedUnitIdeals/DistinguishedOrderProofs/Bridge.lean#L113-L116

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

theorem Formalism.ExponentWindows.G.BR.cf_Fy_nat (x : Fin r → PowerSeries Ks) (i : ℕ) :
    cf (Fy LL lam x) (i : ℤ) = ∑ k, PowerSeries.coeff i (x k) • ((1 : Ks) ⊗ₜ[LL] lam k) := by sorry
