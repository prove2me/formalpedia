-- Prove2me | Theorems.hex_d3.hex_83.Thm_Formalism_L2_lenUnit_pow_sub_one
-- name    : Formalism.L2.lenUnit_pow_sub_one
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T04:33:42.721048+00:00
-- url     : https://prove2.me/theorems/d383cbed-b66d-4700-b301-922398e6a0b2
-- title:
--   L2: len Unit pow sub one
-- statement:
--   The L2 construction uses the len Unit pow sub one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/NormalizedHeckeFactors/TwoPowS0EqTwoPartModulus.lean#L281-L284
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/NormalizedHeckeFactors/TwoPowS0EqTwoPartModulus.lean#L281-L284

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

theorem Formalism.L2.lenUnit_pow_sub_one {O : Type} [CommRing O] (l : ℕ) (ζ : O) (n a : ℕ) (hn : ζ ^ n = 1)
    (ha : Nat.Coprime a n) :
    lenUnit (O := O) l (O ⧸ Ideal.span {ζ ^ a - 1}) = lenUnit (O := O) l (O ⧸ Ideal.span {ζ - 1}) := by sorry
