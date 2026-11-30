-- Prove2me | Theorems.hex_af.hex_ca.Thm_GlobalTheory_CompanionTheory_Ar_HodgeMetric_GramSmooth_exists_basis
-- name    : GlobalTheory.CompanionTheory.Ar.HodgeMetric.GramSmooth.exists_basis
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T14:59:30.339129+00:00
-- url     : https://prove2.me/theorems/afca9725-aa96-5ec4-97ee-2654bd8db50f
-- title:
--   Gram Smooth: exists basis
-- statement:
--   The Gram Smooth construction uses the exists basis property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/PeriodGramSmoothPunctured.lean#L180-L209
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/PeriodGramSmoothPunctured.lean#L180-L209

import Mathlib
import Definitions.hex_c3.hex_bf.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ContDiffUncentre
import Definitions.hex_d5.hex_33.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_CasimirCoefficients_CasChainA
import Definitions.hex_8f.hex_8f.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_PeriodGramSmoothPunctured
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.HodgeMetric GlobalTheory.CompanionTheory.Ar.HodgeMetric.GramSmooth
open Matrix Filter Topology GroundTheory.Heights₂.Heights.Regular
open scoped ContDiff
variable {g : ℕ}

theorem GlobalTheory.CompanionTheory.Ar.HodgeMetric.GramSmooth.exists_basis {n a : ℕ} {Λ : Type} [AddCommGroup Λ] (L : Flat.LogPeriods n a g Λ) :
    ∃ b : Module.Basis (Fin g ⊕ Fin g) ℤ Λ,
      (Matrix.of fun i j => ((L.E (b i) (b j) : ℤ) : ℝ)).det ≠ 0 := by sorry
