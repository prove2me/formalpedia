-- Prove2me | Theorems.hex_6d.hex_0c.Thm_LateralTheory_EtaleTrace_tz_twGen_eq_of_pow
-- name    : LateralTheory.EtaleTrace.tz_twGen_eq_of_pow
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-02T10:41:28.567665+00:00
-- url     : https://prove2.me/theorems/6d0c7ad3-fc8f-5700-af3a-378a4235212e
-- title:
--   Etale Trace: tz tw Gen eq of pow
-- statement:
--   The Etale Trace construction uses the tz tw Gen eq of pow property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleTrace/TwZeroPfGlue.lean#L13-L19
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleTrace/TwZeroPfGlue.lean#L13-L19

import Definitions.hex_63.hex_77.Def_Development_EtaleCohomology_EtaleTrace_TorsionH0PointOfLocalTwist
import Definitions.hex_81.hex_7c.Def_Development_EtaleCohomology_EtaleTrace_TwZeroPfGlue
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry GlobalTheory.EtC Opposite
open LateralTheory LateralTheory.EtaleTrace

theorem LateralTheory.EtaleTrace.tz_twGen_eq_of_pow {q : ℕ} {U : Scheme.{0}} (ζ ξ : Prim q Γ(U, ⊤)) (a : (ZMod q)ˣ)
    (h : ξ.1 = ζ.1 ^ (a : ZMod q).val) : twGen (q := q) 0 ξ = twGen 0 ζ := by sorry
