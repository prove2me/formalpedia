-- Prove2me | Theorems.hex_a5.hex_b5.Thm_GlobalTheory_PiolaAlg_derivation_prod
-- name    : GlobalTheory.PiolaAlg.derivation_prod
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T10:54:30.675816+00:00
-- url     : https://prove2.me/theorems/a5b5de1d-c77e-460f-856b-8914f79b723b
-- title:
--   Piola Alg: derivation prod
-- statement:
--   The Piola Alg construction uses the derivation prod property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PiolaIdentityAdjugateDivergenceFree.lean#L9-L20
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PiolaIdentityAdjugateDivergenceFree.lean#L9-L20

import Mathlib
import Definitions.hex_ce.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PiolaIdentityAdjugateDivergenceFree
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.PiolaAlg
open Finset Matrix
variable {K R : Type} [CommRing K] [CommRing R] [Algebra K R]

theorem GlobalTheory.PiolaAlg.derivation_prod {ι : Type} [DecidableEq ι] (D : Derivation K R R) (f : ι → R) (s : Finset ι) :
    D (∏ i ∈ s, f i) = ∑ k ∈ s, ∏ i ∈ s, Function.update f k (D (f k)) i := by sorry
