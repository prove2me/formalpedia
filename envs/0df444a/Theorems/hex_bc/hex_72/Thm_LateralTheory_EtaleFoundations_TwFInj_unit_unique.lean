-- Prove2me | Theorems.hex_bc.hex_72.Thm_LateralTheory_EtaleFoundations_TwFInj_unit_unique
-- name    : LateralTheory.EtaleFoundations.TwFInj.unit_unique
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-02T13:57:44.059774+00:00
-- url     : https://prove2.me/theorems/bc720b4f-54de-5f63-82e3-c45526367e3b
-- title:
--   Tw FInj: unit unique
-- statement:
--   The Tw FInj construction uses the unit unique property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/TateTwists/TwFGenInjPf.lean#L17-L19
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/TateTwists/TwFGenInjPf.lean#L17-L19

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

theorem LateralTheory.EtaleFoundations.TwFInj.unit_unique {k : Type} [Field k] {q : ℕ} [NeZero q] {z : k} (hz : IsPrimitiveRoot z q)
    {u v : (ZMod q)ˣ} (h : z ^ (u : ZMod q).val = z ^ (v : ZMod q).val) : u = v := by sorry
