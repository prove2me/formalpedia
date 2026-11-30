-- Prove2me | Theorems.hex_bc.hex_6c.Thm_Formalism_MainNotions_Gaps_SizeBoundsAlt_Bd_word
-- name    : Formalism.MainNotions.Gaps.SizeBoundsAlt.Bd_word
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T19:59:10.494131+00:00
-- url     : https://prove2.me/theorems/bc6c396e-2b23-5d05-b44b-b7a9aebaf601
-- title:
--   Size Bounds Alt: Bd word
-- statement:
--   The Size Bounds Alt construction uses the Bd word property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GenusPolyhedralBounds/RelativeIndexClassSets/LogSupSumLeOfNonvanishingDetLimit.lean#L1448-L1455
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GenusPolyhedralBounds/RelativeIndexClassSets/LogSupSumLeOfNonvanishingDetLimit.lean#L1448-L1455

import Mathlib
import Definitions.hex_60.hex_bb.Def_Formalism_LocalRingCardinality_DataArith
import Definitions.hex_b5.hex_8b.Def_Formalism_FilteredPoleLength_LocalDescentLevels_InvFromBlocksApplyZero
import Definitions.hex_b9.hex_08.Def_Formalism_PeriodIntegrals_Transference
import Definitions.hex_fa.hex_54.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_TransferenceMinima
import Definitions.hex_ac.hex_d2.Def_Formalism_SharpRestriction_Divisibility_WeightAlgebra
import Definitions.hex_1f.hex_5c.Def_Formalism_LogFactorialIndices_SignedSubspaceIndex_IdxBase
import Definitions.hex_51.hex_a1.Def_Formalism_LogFactorialIndices_SignedSubspaceIndex_IdxDet
import Definitions.hex_cc.hex_69.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_PairedCharacterCondition
import Definitions.hex_be.hex_9d.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_LogSupSumLeOfNonvanishingDetLimit
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Module Formalism.BasicNotions
open Formalism Formalism.MainNotions Formalism.MainNotions.Gaps Formalism.MainNotions.Gaps.SizeBoundsAlt
variable {R : Type} [CommRing R] {ι : Type} {W : Type} {G : W → Type} [∀ w, AddCommGroup (G w)]
  (inc : ∀ w, G w →+ R) (n : ∀ w, G w → ℝ)
variable {inc n}

theorem Formalism.MainNotions.Gaps.SizeBoundsAlt.Bd_word (h0 : ∀ w, n w 0 = 0) (hnn : ∀ w x, 0 ≤ n w x) (hadd : ∀ w x y, n w (x + y) ≤ n w x + n w y)
    {add : W → W → W}
    (hmul : ∀ w w' (F : G w) (F' : G w'), ∃ H : G (add w w'), inc _ H = inc w F * inc w' F' ∧ n _ H ≤ n w F * n w' F')
    {wL wθ : W} {I : Type} [Fintype I] (s : I → MvPolynomial ι R) (S : ℝ) (hs : ∀ i, Bd inc n wL (s i) S)
    (θ : G wθ) (al : I → ℕ) :
    Bd inc n (wtIter add wL wθ (∑ i, al i)) ((∏ i, s i ^ al i) * MvPolynomial.C (inc wθ θ))
      (S ^ (∑ i, al i) * n wθ θ) := by sorry
