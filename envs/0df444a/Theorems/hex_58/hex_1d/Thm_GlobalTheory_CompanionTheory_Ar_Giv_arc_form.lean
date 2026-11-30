-- Prove2me | Theorems.hex_58.hex_1d.Thm_GlobalTheory_CompanionTheory_Ar_Giv_arc_form
-- name    : GlobalTheory.CompanionTheory.Ar.Giv.arc_form
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T09:41:09.616853+00:00
-- url     : https://prove2.me/theorems/581d08f6-3191-573a-8f72-baa2d6bf0ea2
-- title:
--   Giv: arc form
-- statement:
--   The Giv construction uses the arc form property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/AlgebraProofs/DualStackedExceptionalBase.lean#L67-L80
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/AlgebraProofs/DualStackedExceptionalBase.lean#L67-L80

import Mathlib
import Definitions.hex_dd.hex_a1.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_StatementsDualStackedExcChart
import Definitions.hex_53.hex_af.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_DualStackedGraphBihomogeneous
import Definitions.hex_a2.hex_9c.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_DualStackedExceptionalBase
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
open GroundTheory.Heights₂.Heights ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI.I4 MvPolynomial NumberField Matrix
noncomputable section
variable {K : Type} [Field K] {i m : ℕ}

theorem GlobalTheory.CompanionTheory.Ar.Giv.arc_form (p : K) (y₀ : Fin i → K) (g : Fin m → Fin i → K) (φ : Fin i → K) :
    eval₂Hom (C : K →+* MvPolynomial (Fin (m + 1)) K)
        (fun j => C p * (C (y₀ j) * X 0 + ∑ l, C (g l j) * X l.succ)) (∑ j, C (φ j) * X j) =
      C p * (C (φ ⬝ᵥ y₀) * X 0 + ∑ l, C (φ ⬝ᵥ g l) * X l.succ) := by sorry
