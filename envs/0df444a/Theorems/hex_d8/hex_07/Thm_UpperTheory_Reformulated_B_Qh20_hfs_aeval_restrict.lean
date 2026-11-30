-- Prove2me | Theorems.hex_d8.hex_07.Thm_UpperTheory_Reformulated_B_Qh20_hfs_aeval_restrict
-- name    : UpperTheory.Reformulated.B.Qh20.hfs_aeval_restrict
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T17:08:04.213453+00:00
-- url     : https://prove2.me/theorems/d8072353-004c-4517-a3ad-8a527a173eab
-- title:
--   Qh20: hfs aeval restrict
-- statement:
--   The Qh20 construction uses the hfs aeval restrict property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/IntegralCasts/CapelliIdentities/HfsAevalRestrict.lean#L3-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/IntegralCasts/CapelliIdentities/HfsAevalRestrict.lean#L3-L24

import Mathlib
import Definitions.hex_66.hex_41.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_HfsAevalRestrict
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

theorem UpperTheory.Reformulated.B.Qh20.hfs_aeval_restrict :
    ∀ {L W : Type} [inst : Field L] [inst_1 : AddCommGroup W]
    [inst_2 : _root_.Module L W] (f : Module.End L W) {p : Submodule L W} (h : ∀ x ∈ p, (f : W → W) x ∈ p)
    (q : Polynomial L) (x : ↥p),
    (↑(((Polynomial.aeval (LinearMap.restrict f h) : Polynomial L → ↥p →ₗ[L] ↥p) q : ↥p → ↥p) x) : W) =
      ((Polynomial.aeval f : Polynomial L → Module.End L W) q : W → W) (↑x : W) := by sorry
