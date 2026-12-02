-- Prove2me | Theorems.hex_a6.hex_64.Thm_LateralTheory_EtaleFoundations_TwFInj_ex_spec
-- name    : LateralTheory.EtaleFoundations.TwFInj.ex_spec
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-02T13:57:59.482236+00:00
-- url     : https://prove2.me/theorems/a6640bdf-e10b-5cf0-94f0-4668413406dd
-- title:
--   Tw FInj: ex spec
-- statement:
--   The Tw FInj construction uses the ex spec property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/TateTwists/TwFGenInjPf.lean#L39-L40
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/TateTwists/TwFGenInjPf.lean#L39-L40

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
variable {q : ℕ} [NeZero q] {B : Type} [CommRing B] {k : Type} [Field k] (π : B →+* k) {z : k}
  (hz : IsPrimitiveRoot z q)

theorem LateralTheory.EtaleFoundations.TwFInj.ex_spec (ξ : Prim q B) : π ξ.1 = z ^ (ex π hz ξ : ZMod q).val := by sorry
