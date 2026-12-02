-- Prove2me | Theorems.hex_94.hex_53.Thm_LateralTheory_EtaleFoundations_TwFInj_pow_mod_eq
-- name    : LateralTheory.EtaleFoundations.TwFInj.pow_mod_eq
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-02T13:57:55.822192+00:00
-- url     : https://prove2.me/theorems/9453d272-5441-592b-bd99-6eea502aa7b9
-- title:
--   Tw FInj: pow mod eq
-- statement:
--   The Tw FInj construction uses the pow mod eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/TateTwists/TwFGenInjPf.lean#L13-L15
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/TateTwists/TwFGenInjPf.lean#L13-L15

import Definitions.hex_4f.hex_eb.Def_Development_EtaleCohomology_TateTwists_GenConnPf
import Definitions.hex_9c.hex_8e.Def_Development_EtaleCohomology_TateTwists_TwFGenInjPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC
open LateralTheory LateralTheory.EtaleFoundations LateralTheory.EtaleFoundations.TwFInj

theorem LateralTheory.EtaleFoundations.TwFInj.pow_mod_eq {k : Type} [Field k] {q : ℕ} {z : k} (hz : IsPrimitiveRoot z q) (n : ℕ) :
    z ^ n = z ^ (n % q) := by sorry
