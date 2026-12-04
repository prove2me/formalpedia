-- Prove2me | Theorems.hex_6e.hex_97.Thm_GlobalTheory_CompanionTheory_ThetaCoord_Cont_pure_bound
-- name    : GlobalTheory.CompanionTheory.ThetaCoord.Cont.pure_bound
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T18:16:38.360341+00:00
-- url     : https://prove2.me/theorems/6e977947-badd-5b22-bd14-7f56abd72d52
-- title:
--   Cont: pure bound
-- statement:
--   The Cont construction uses the pure bound property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/IndicatorMemSBOfIsClopen.lean#L94-L159
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/IndicatorMemSBOfIsClopen.lean#L94-L159

import Mathlib
import Definitions.hex_e9.hex_19.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsUnitDom
import Definitions.hex_34.hex_6d.Def_Development_AutomorphicSpectrum_Proofs_MembershipProofs_ThetaDistributionNonzeroAdmissible
import Definitions.hex_96.hex_5d.Def_Development_AutomorphicSpectrum_Proofs_MembershipProofs_ThetaSumAdmissibility
import Definitions.hex_67.hex_09.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IndicatorMemSBOfIsClopen
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix GlobalTheory.WeilM Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes MeasureTheory GlobalTheory.CompanionTheory.ThetaCoord
open scoped GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels ContDiff
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.ThetaCoord GlobalTheory.CompanionTheory.ThetaCoord.Cont
variable {F : Type} [Field F] [NumberField F] {κ : Type}
open scoped Classical

theorem GlobalTheory.CompanionTheory.ThetaCoord.Cont.pure_bound [Fintype κ] (f : SchwartzMap (κ → mixedEmbedding.mixedSpace F) ℂ)
    {g : (κ → FiniteAdeleRing (𝓞 F) F) → ℂ} (hg : g ∈ SB (κ → FiniteAdeleRing (𝓞 F) F))
    {K : Set (κ → AF F)} (hK : IsCompact K) :
    ∃ u : (κ → F) → ℝ, Summable u ∧ ∀ ξ, ∀ a ∈ K, ‖pureA F f g (ratA ξ + a)‖ ≤ u ξ := by sorry
