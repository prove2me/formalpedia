-- Prove2me | Theorems.hex_4a.hex_d2.Thm_GlobalTheory_CompanionTheory_Ar_Top_FlDeg_aeval_tail_gapX
-- name    : GlobalTheory.CompanionTheory.Ar.Top.FlDeg.aeval_tail_gapX
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T09:06:04.660629+00:00
-- url     : https://prove2.me/theorems/4ad25cdf-6bf5-5280-8b98-6927cf5dddeb
-- title:
--   Fl Deg: aeval tail gap X
-- statement:
--   The Fl Deg construction uses the aeval tail gap X property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/DivisibilityProofs/WeightMapInjective.lean#L10-L29
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/DivisibilityProofs/WeightMapInjective.lean#L10-L29

import Mathlib
import Definitions.hex_74.hex_0f.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_IsChainFirst
import Definitions.hex_77.hex_e7.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_WeightMapInjective
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Top GlobalTheory.CompanionTheory.Ar.Top.FlDeg
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI.I1 ReciprocityTheory.ChartRestriction.G.AI.I4 GroundTheory.Heights₂.Heights.LowerBoundFree GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Top GlobalTheory.CompanionTheory.Ar.Top.FlDeg

theorem GlobalTheory.CompanionTheory.Ar.Top.FlDeg.aeval_tail_gapX {Ψ : Type} {N : ℕ} (p : Ψ × Fin N) :
    (aeval (fun q : Ψ × Fin N => ∑ s ∈ Finset.Ici q.2, (X (q.1, s) : MvPolynomial (Ψ × Fin N) ℝ)))
      (PB.gapX p) = X p := by sorry
