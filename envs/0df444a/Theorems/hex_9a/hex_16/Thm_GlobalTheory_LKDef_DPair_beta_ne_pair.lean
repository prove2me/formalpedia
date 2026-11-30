-- Prove2me | Theorems.hex_9a.hex_16.Thm_GlobalTheory_LKDef_DPair_beta_ne_pair
-- name    : GlobalTheory.LKDef.DPair.beta_ne_pair
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T19:05:32.854669+00:00
-- url     : https://prove2.me/theorems/9a16caf5-090e-5f60-aa43-f3645faba885
-- title:
--   DPair: beta ne pair
-- statement:
--   The DPair construction uses the beta ne pair property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/DiagHermitianTrivialOfSumFourSquares.lean#L189-L201
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/DiagHermitianTrivialOfSumFourSquares.lean#L189-L201

import Mathlib
import Definitions.hex_52.hex_ed.Def_Development_AbelianVarietyTheory_Definitions_Divisors_MarkedSumIrr
import Definitions.hex_11.hex_54.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SimilitudePairGramInvCongruent
import Definitions.hex_f3.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RelatedPairsSamePolarization
import Definitions.hex_d0.hex_18.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DiagHermitianTrivialOfSumFourSquares
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix NumberField GlobalTheory.LKTrip GlobalTheory.LKRes GlobalTheory.LKMid
open scoped TensorProduct Classical
open GlobalTheory GlobalTheory.LKDef
variable {p : ℕ} [Fact p.Prime]
open GlobalTheory.LKDef.DPair
variable {G : HTGroup p}

theorem GlobalTheory.LKDef.DPair.beta_ne_pair (P : DPair G) (Q : Pair G) (v : InfinitePlace G.F) (hv : sigPosH (G.gram_herm v) = 1)
    (y : Fin G.n → ℂ) (hy : (star y ⬝ᵥ (G.gram v *ᵥ y)).re < 0) : P.β ≠ Q.β := by sorry
