-- Prove2me | Theorems.hex_a8.hex_7c.Thm_KStar_Cstarloc_gram_comb
-- name    : KStar.Cstarloc.gram_comb
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T01:48:23.815078+00:00
-- url     : https://prove2.me/theorems/a87cd828-f94e-4fe3-bf42-abd806341591
-- title:
--   Cstarloc: gram comb
-- statement:
--   The Cstarloc construction uses the gram comb property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CyclotomicBounds/ClassNumberBounds/UnimodularGram/IsUnimodIffGram.lean#L44-L51
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CyclotomicBounds/ClassNumberBounds/UnimodularGram/IsUnimodIffGram.lean#L44-L51

import Definitions.hex_ed.hex_17.Def_Development_AutomorphicArithmetic_CyclotomicBounds_ClassNumberBounds_UnimodularGram_StarRingOfInvolution
import Definitions.hex_81.hex_20.Def_Development_AutomorphicArithmetic_CyclotomicBounds_ClassNumberBounds_UnimodularGram_IsUnimodIffGram
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open KStar KStar.Cstarloc
variable {R : Type*} [CommRing R] [StarRing R] {M : Type*} [AddCommGroup M] [Module R M]

theorem KStar.Cstarloc.gram_comb {ι κ : Type*} [Fintype κ] (h : Sesq R M) (x : κ → M) (P : Matrix ι κ R) :
    gram h (fun i => ∑ j, P i j • x j) = P * gram h x * P.conjTranspose := by sorry
