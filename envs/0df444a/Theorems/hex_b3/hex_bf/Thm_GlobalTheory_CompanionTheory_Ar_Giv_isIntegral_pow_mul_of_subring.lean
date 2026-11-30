-- Prove2me | Theorems.hex_b3.hex_bf.Thm_GlobalTheory_CompanionTheory_Ar_Giv_isIntegral_pow_mul_of_subring
-- name    : GlobalTheory.CompanionTheory.Ar.Giv.isIntegral_pow_mul_of_subring
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T09:33:32.82189+00:00
-- url     : https://prove2.me/theorems/b3bf5b3b-7257-5d8c-9855-51092804a41a
-- title:
--   Giv: is Integral pow mul of subring
-- statement:
--   The Giv construction uses the is Integral pow mul of subring property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/AlgebraProofs/NormFormGaussBoundHolds.lean#L12-L62
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/AlgebraProofs/NormFormGaussBoundHolds.lean#L12-L62

import Mathlib
import Definitions.hex_79.hex_77.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsNormFormGaussBound
import Definitions.hex_3a.hex_48.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PDehomNormPIntegral
import Definitions.hex_b7.hex_cf.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_NormFormGaussBoundHolds
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Giv
open MvPolynomial GroundTheory.Heights₂.Heights.HilbertSamuel
noncomputable section

theorem GlobalTheory.CompanionTheory.Ar.Giv.isIntegral_pow_mul_of_subring {A Ω : Type*} [CommRing A] [CommRing Ω] [Algebra A Ω] (R : Subring Ω)
    (w : Ω) (hw : ∃ r, algebraMap A Ω r = w)
    (hR : ∀ a ∈ R, ∃ e : ℕ, ∃ r : A, algebraMap A Ω r = w ^ e * a) {u : Ω} (hu : IsIntegral R u) :
    ∃ e : ℕ, IsIntegral A (w ^ e * u) := by sorry
