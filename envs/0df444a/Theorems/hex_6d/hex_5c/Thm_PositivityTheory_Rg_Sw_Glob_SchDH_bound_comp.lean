-- Prove2me | Theorems.hex_6d.hex_5c.Thm_PositivityTheory_Rg_Sw_Glob_SchDH_bound_comp
-- name    : PositivityTheory.Rg.Sw.Glob.SchDH.bound_comp
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-10T14:08:44.420481+00:00
-- url     : https://prove2.me/theorems/6d5c58d9-35eb-5ecc-8caa-441ab526c5f6
-- title:
--   Sch DH: bound comp
-- statement:
--   The Sch DH construction uses the bound comp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/SiegelWeilProof/HolomorphicContinuation/GlobalGaussLaws/NormIterFstComp.lean#L41-L135
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/SiegelWeilProof/HolomorphicContinuation/GlobalGaussLaws/NormIterFstComp.lean#L41-L135

import Definitions.hex_08.hex_60.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_GlobalGaussLaws_AwayFact
import Definitions.hex_80.hex_44.Def_Development_AutomorphicSpectrum_Proofs_MembershipProofs_BoundMulTranslate
import Definitions.hex_d3.hex_b6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsSchwartzPolyMulGauss
import Definitions.hex_24.hex_07.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HasDerivAtEvalCurveOfDerivation
import Definitions.hex_bf.hex_a5.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_GlobalGaussLaws_NormIterFstComp
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Filter Topology MvPolynomial Set
open scoped ContDiff
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.Sw PositivityTheory.Rg.Sw.Glob PositivityTheory.Rg.Sw.Glob.SchDH
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem PositivityTheory.Rg.Sw.Glob.SchDH.bound_comp (φ : SchwartzMap E ℂ) (A : ℝ → E →L[ℝ] E) (hA : ContDiff ℝ ∞ A)
    (hinv : ∀ t y, A (-t) (A t y) = y) (k N : ℕ) :
    ∃ C, ∀ p : ℝ, ‖p - 0‖ ≤ 1 → ∀ x : E,
      ‖x‖ ^ k * ‖iteratedFDeriv ℝ N (fun q : ℝ × E => φ (A q.1 q.2)) (p, x)‖ ≤ C := by sorry
