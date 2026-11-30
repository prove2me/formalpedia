-- Prove2me | Theorems.hex_7c.hex_9a.Thm_Formalism_L2_two_pow_s0_eq_two_part_modulus
-- name    : Formalism.L2.two_pow_s0_eq_two_part_modulus
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T00:56:27.573921+00:00
-- url     : https://prove2.me/theorems/7c9ac1fb-1318-458a-b2a1-02ee3f60979f
-- title:
--   L2: two pow s0 eq two part modulus
-- statement:
--   The L2 construction uses the two pow s0 eq two part modulus property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/NormalizedHeckeFactors/TwoPowS0EqTwoPartModulus.lean#L157-L158
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/NormalizedHeckeFactors/TwoPowS0EqTwoPartModulus.lean#L157-L158

import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_b9.hex_7f.Def_Formalism_LocalToGlobal_GaloisLevelStructure_TiedHecke
import Definitions.hex_07.hex_f0.Def_Formalism_LocalToGlobal_NormalizedHeckeFactors_TwoPowS0EqTwoPartModulus
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions NumberField IsDedekindDomain ReciprocityTheory.Gal
open Formalism Formalism.L2
variable (D : D7)

theorem Formalism.L2.two_pow_s0_eq_two_part_modulus (i : D.nd.Loc) (h : D.nd.l i = 2) : 2 ^ D.nd.s0 i = ordProj[2] D.host.QS := by sorry
