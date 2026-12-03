-- Prove2me | Theorems.hex_90.hex_ea.Thm_LateralTheory_KummerTheory_KerPf_smul_zero_of
-- name    : LateralTheory.KummerTheory.KerPf.smul_zero_of
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-02T23:45:50.058917+00:00
-- url     : https://prove2.me/theorems/90ea50c2-3eb2-559d-a19e-f0465d57f466
-- title:
--   Ker Pf: smul zero of
-- statement:
--   The Ker Pf construction uses the smul zero of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/KummerTheory/AdicLimPfKer.lean#L30-L31
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/KummerTheory/AdicLimPfKer.lean#L30-L31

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
omit [Fact l.Prime]

theorem LateralTheory.KummerTheory.KerPf.smul_zero_of (E : Spc) (n i : ℤ) (k b : ℕ) (hkb : k ≤ b) (z : Ht (l ^ k) E n i) : (l ^ b) • z = 0 := by sorry
