-- Prove2me | Theorems.hex_b9.hex_c4.Thm_LateralTheory_KummerTheory_KerPf_redk
-- name    : LateralTheory.KummerTheory.KerPf.redk
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-02T23:45:50.158711+00:00
-- url     : https://prove2.me/theorems/b9c4a906-3fee-5bef-bd41-9ac0fc452469
-- title:
--   Ker Pf: redk
-- statement:
--   The Ker Pf construction uses the redk property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/KummerTheory/AdicLimPfKer.lean#L17-L27
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/KummerTheory/AdicLimPfKer.lean#L17-L27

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
variable (l : ℕ) [Fact l.Prime]

theorem LateralTheory.KummerTheory.KerPf.redk (hA : A11) (E : Spc) (n i : ℤ) (x : Hl l E n i) (m : ℕ) :
    ∀ a : ℕ, red (l ^ (m + a)) (l ^ m) E n i (x.1 (m + a)) = x.1 m := by sorry
