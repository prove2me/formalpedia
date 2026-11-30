-- Prove2me | Theorems.hex_98.hex_7a.Thm_GlobalTheory_CompanionTheory_Ar_Sl_SelfDualCovol_re_dotProduct_star
-- name    : GlobalTheory.CompanionTheory.Ar.Sl.SelfDualCovol.re_dotProduct_star
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T10:18:45.28286+00:00
-- url     : https://prove2.me/theorems/987a4a96-9327-4760-b924-423e37084194
-- title:
--   Self Dual Covol: re dot Product star
-- statement:
--   The Self Dual Covol construction uses the re dot Product star property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/FundamentalDomainRiemannForm.lean#L18-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/FundamentalDomainRiemannForm.lean#L18-L23

import Mathlib
import Definitions.hex_5d.hex_3f.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_FundamentalDomainRiemannForm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Sl GlobalTheory.CompanionTheory.Ar.Sl.SelfDualCovol

theorem GlobalTheory.CompanionTheory.Ar.Sl.SelfDualCovol.re_dotProduct_star {g : ℕ} (z w : Fin g → ℂ) :
    (z ⬝ᵥ star w).re = ∑ a, (stdBasis g).repr z a * (stdBasis g).repr w a := by sorry
