-- Prove2me | Theorems.hex_80.hex_1a.Thm_Formalism_L2_span_pow_sub_one
-- name    : Formalism.L2.span_pow_sub_one
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T17:35:40.249314+00:00
-- url     : https://prove2.me/theorems/801ad7c5-e855-4cdb-9a21-11bf2b618718
-- title:
--   L2: span pow sub one
-- statement:
--   The L2 construction uses the span pow sub one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/NormalizedHeckeFactors/TwoPowS0EqTwoPartModulus.lean#L253-L279
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/NormalizedHeckeFactors/TwoPowS0EqTwoPartModulus.lean#L253-L279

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

theorem Formalism.L2.span_pow_sub_one {A : Type} [CommRing A] (ζ : A) (n a : ℕ) (hn : ζ ^ n = 1) (ha : Nat.Coprime a n) :
    Ideal.span {ζ ^ a - 1} = Ideal.span {ζ - 1} := by sorry
