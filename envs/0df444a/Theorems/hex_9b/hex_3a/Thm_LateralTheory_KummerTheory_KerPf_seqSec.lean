-- Prove2me | Theorems.hex_9b.hex_3a.Thm_LateralTheory_KummerTheory_KerPf_seqSec
-- name    : LateralTheory.KummerTheory.KerPf.seqSec
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-02T23:45:42.74926+00:00
-- url     : https://prove2.me/theorems/9b3ab9a9-7ab5-58c2-b394-cc128be0f4f6
-- title:
--   Ker Pf: seq Sec
-- statement:
--   The Ker Pf construction uses the seq Sec property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/KummerTheory/AdicLimPfKer.lean#L11-L13
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/KummerTheory/AdicLimPfKer.lean#L11-L13

import Definitions.hex_6e.hex_02.Def_Development_EtaleCohomology_KummerTheory_AdicLimPf
import Definitions.hex_82.hex_1e.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_ImportsBisTail
import Definitions.hex_0b.hex_7f.Def_Development_EtaleCohomology_KummerTheory_AdicLimPfKer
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
universe u
open LateralTheory LateralTheory.KummerTheory LateralTheory.KummerTheory.KerPf

theorem LateralTheory.KummerTheory.KerPf.seqSec (S : ℕ → Type u) [∀ a, Finite (S a)] [∀ a, Nonempty (S a)] (t : ∀ a, S (a + 1) → S a) :
    ∃ s : ∀ a, S a, ∀ a, t a (s (a + 1)) = s a := by sorry
