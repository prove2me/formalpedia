-- Prove2me | Theorems.hex_c6.hex_4d.Thm_LateralTheory_E_TorSecPf_eps_mul_sum
-- name    : LateralTheory.E.TorSecPf.eps_mul_sum
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T19:57:28.849853+00:00
-- url     : https://prove2.me/theorems/c64ddb80-1fd8-5247-84a4-df1e8b4cc755
-- title:
--   Tor Sec Pf: eps mul sum
-- statement:
--   The Tor Sec Pf construction uses the eps mul sum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/TorSecPf.lean#L96-L101
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/TorSecPf.lean#L96-L101

import Definitions.hex_f1.hex_a1.Def_Development_EtaleCohomology_EtaleSheaves_LCSplitPf
import Definitions.hex_14.hex_9b.Def_Development_EtaleCohomology_EtaleSheaves_TorSecPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open LateralTheory.E.t_E1Cut LateralTheory.E.LCSplitPf
open LateralTheory LateralTheory.E LateralTheory.E.TorSecPf
variable {q : ℕ} [NeZero q] {A : Type} [CommRing A] {ε : ZMod q → A}

theorem LateralTheory.E.TorSecPf.eps_mul_sum (hε : CompleteOrthogonalIdempotents ε) (d : ZMod q) (z : ZMod q → A) :
    ε d * ∑ c, ε c * z c = ε d * z d := by sorry
