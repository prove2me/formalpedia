-- Prove2me | Theorems.hex_ac.hex_a2.Thm_GlobalTheory_ModNBasis_primes_finite
-- name    : GlobalTheory.ModNBasis.primes_finite
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T10:47:18.029732+00:00
-- url     : https://prove2.me/theorems/aca221f8-07ad-4cb1-8def-f3790bd3a09e
-- title:
--   Mod NBasis: primes finite
-- statement:
--   The Mod NBasis construction uses the primes finite property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsBasisModN.lean#L20-L46
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsBasisModN.lean#L20-L46

import Mathlib
import Definitions.hex_bb.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsBasisModN
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField
open GlobalTheory GlobalTheory.ModNBasis
variable {O : Type*} [CommRing O] [IsDedekindDomain O]

theorem GlobalTheory.ModNBasis.primes_finite {n : O} (hn0 : n ≠ 0) :
    {P : Ideal (Localization (primeToSub n)) | P.IsPrime}.Finite := by sorry
