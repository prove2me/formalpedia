-- Prove2me | Theorems.hex_66.hex_87.Thm_GlobalTheory_CompanionTheory_LTPer_Tilt_near_sum
-- name    : GlobalTheory.CompanionTheory.LTPer.Tilt.near_sum
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T23:36:12.355483+00:00
-- url     : https://prove2.me/theorems/66877bae-e16a-5456-bb2c-53551c119876
-- title:
--   Tilt: near sum
-- statement:
--   The Tilt construction uses the near sum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/NormSubLeOfNear.lean#L138-L146
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/NormSubLeOfNear.lean#L138-L146

import Mathlib
import Definitions.hex_ce.hex_30.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_EvalMod
import Definitions.hex_cd.hex_e7.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ValuationLtOneOfEq
import Definitions.hex_46.hex_55.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LocalEmbeddingRangeEqField
import Definitions.hex_c8.hex_72.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsUniformizerGaloisAction
import Definitions.hex_92.hex_77.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_NormSubLeOfNear
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Neutral.B1 Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.L2.Host Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations
open GlobalTheory.HeckeGal GlobalTheory.Pst GlobalTheory.TripleGal GlobalTheory.CompanionTheory.LTHodge GlobalTheory.CompanionTheory.LTPer
open scoped Classical
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.LTPer GlobalTheory.CompanionTheory.LTPer.Tilt
variable {l : ℕ} [Fact l.Prime]
variable {ρ : ℝ}

theorem GlobalTheory.CompanionTheory.LTPer.Tilt.near_sum (hρ : ‖(l : ℂ_[l])‖ ≤ ρ) {ι : Type*} (s : Finset ι) {x : ι → Tl l}
    {A : ι → ℂ_[l]} (hx : ∀ i ∈ s, ‖sh (x i) - A i‖ ≤ ρ) :
    ‖sh (∑ i ∈ s, x i) - ∑ i ∈ s, A i‖ ≤ ρ := by sorry
