-- Prove2me | Theorems.hex_a1.hex_ef.Thm_GlobalTheory_CompanionTheory_EisTF_exists_schwartz
-- name    : GlobalTheory.CompanionTheory.EisTF.exists_schwartz
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T22:02:24.544675+00:00
-- url     : https://prove2.me/theorems/a1ef2374-be28-5373-b939-0e646e37243c
-- title:
--   Eis TF: exists schwartz
-- statement:
--   The Eis TF construction uses the exists schwartz property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ProdFunHasCompactSupport.lean#L52-L58
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ProdFunHasCompactSupport.lean#L52-L58

import Mathlib
import Definitions.hex_e0.hex_41.Def_Development_WeilBound_RepresentationTheoryGL_EisensteinSeries_SiegelEisensteinHalfPlane_UnitTestFunctions_LiftUnit
import Definitions.hex_a6.hex_4e.Def_GroundTheory_AutomorphicForms_CuspidalDiscreteness_SiegelConj
import Definitions.hex_02.hex_8e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ProdFunHasCompactSupport
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField NumberField.mixedEmbedding IsDedekindDomain Matrix MeasureTheory Filter Topology
open scoped NumberField.AdeleRing SchwartzMap Classical ContDiff
set_option synthInstance.maxSize 1000
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.EisTF
open PositivityTheory.RgEis PositivityTheory.RgEis.TF GroundTheory.Global GroundTheory.Automorphic GroundTheory.Global.IdeleGroup
variable {k : Type} [Field k] [NumberField k]

theorem GlobalTheory.CompanionTheory.EisTF.exists_schwartz {κ : Type} [Fintype κ] {F : {w : InfinitePlace k // w.IsReal} → (κ → ℝ) → ℝ}
    {G : (κ → ℂ) → ℝ} (hF : ∀ w, ContDiff ℝ (⊤ : ℕ∞) (F w)) (hFc : ∀ w, HasCompactSupport (F w))
    (hG : ContDiff ℝ (⊤ : ℕ∞) G) (hGc : HasCompactSupport G) :
    ∃ φ : 𝓢(κ → mixedSpace k, ℂ), ∀ x, φ x = (prodFun F G x : ℂ) := by sorry
