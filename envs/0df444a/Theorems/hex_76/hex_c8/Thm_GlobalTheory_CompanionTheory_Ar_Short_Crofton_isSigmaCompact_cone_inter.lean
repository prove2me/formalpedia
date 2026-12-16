-- Prove2me | Theorems.hex_76.hex_c8.Thm_GlobalTheory_CompanionTheory_Ar_Short_Crofton_isSigmaCompact_cone_inter
-- name    : GlobalTheory.CompanionTheory.Ar.Short.Crofton.isSigmaCompact_cone_inter
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T13:15:55.775483+00:00
-- url     : https://prove2.me/theorems/76c878cf-48c0-56db-8254-0c0fa6d881e4
-- title:
--   Crofton: is Sigma Compact cone inter
-- statement:
--   The Crofton construction uses the is Sigma Compact cone inter property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/AlgebraProofs/IsSigmaCompactConeInter.lean#L28-L34
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/AlgebraProofs/IsSigmaCompactConeInter.lean#L28-L34

import Mathlib
import Definitions.hex_3c.hex_68.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_IsScaleStable
import Definitions.hex_5a.hex_fd.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_IsSigmaCompactConeInter
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Short GlobalTheory.CompanionTheory.Ar.Short.Crofton
open GroundTheory.Heights₂.Heights MeasureTheory MvPolynomial Matrix
open scoped ENNReal

theorem GlobalTheory.CompanionTheory.Ar.Short.Crofton.isSigmaCompact_cone_inter {n : ℕ} (h : HermNorm n) (J : Ideal (MvPolynomial (Fin n) ℂ))
    {A : Set (EuclideanSpace ℂ (Fin n))} (hA : IsOpen A) : IsSigmaCompact (coneSet h J ∩ A) := by sorry
