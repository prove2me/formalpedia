-- Prove2me | Theorems.hex_a3.hex_20.Thm_LateralTheory_E_ResBijPf_surj
-- name    : LateralTheory.E.ResBijPf.surj
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T19:54:17.815452+00:00
-- url     : https://prove2.me/theorems/a32039f3-5c70-427b-bc35-e6b26071974f
-- title:
--   Res Bij Pf: surj
-- statement:
--   The Res Bij Pf construction uses the surj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/ResBijPf.lean#L67-L127
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/ResBijPf.lean#L67-L127

import Definitions.hex_53.hex_44.Def_Development_EtaleCohomology_EtaleSheaves_HZeroPf
import Definitions.hex_47.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SecClass
import Definitions.hex_97.hex_f8.Def_Development_EtaleCohomology_EtaleSheaves_ResBijPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC
open LateralTheory LateralTheory.E LateralTheory.E.ResBijPf
variable {q : ℕ} {i : ℤ}

theorem LateralTheory.E.ResBijPf.surj (hT : TwSec) [NeZero q] {U : Scheme.{0}} [ConnectedSpace U] (ζ : Prim q Γ(U, ⊤))
    (s : Sec (tw q i) U) : ∃ k : ℕ, s = k • twGen i ζ := by sorry
