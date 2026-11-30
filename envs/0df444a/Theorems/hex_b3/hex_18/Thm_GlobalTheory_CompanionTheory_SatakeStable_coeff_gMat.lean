-- Prove2me | Theorems.hex_b3.hex_18.Thm_GlobalTheory_CompanionTheory_SatakeStable_coeff_gMat
-- name    : GlobalTheory.CompanionTheory.SatakeStable.coeff_gMat
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-30T15:51:58.158163+00:00
-- url     : https://prove2.me/theorems/b318385b-d766-540d-8e26-b9480334462a
-- title:
--   Satake Stable: coeff g Mat
-- statement:
--   The Satake Stable construction uses the coeff g Mat property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/UnipCMemIntegralGL.lean#L155-L160
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/UnipCMemIntegralGL.lean#L155-L160

import Mathlib
import Definitions.hex_18.hex_02.Def_Development_WeilBound_CoreStatements_PublishedTheorems_JacquetShalikaBound_FormQuasiInvariantMirabolic
import Definitions.hex_fb.hex_a2.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnipCMemIntegralGL
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open MeasureTheory Matrix GroundTheory.Automorphic GroundTheory.Automorphic.GLnLocal GroundTheory.Automorphic.Iwasawa
  GroundTheory.Automorphic.Spherical PositivityTheory.JacquetShalikaLocal
open scoped ValuativeRel
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SatakeStable
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {n : ℕ}
attribute [local instance] GlobalTheory.CompanionTheory.SatakeStable.fintypeResidueStable
variable {V : Type} [AddCommGroup V] [Module ℂ V] {ρ : Representation ℂ (GL (Fin n) F) V}
  {B : V →ₗ⋆[ℂ] V →ₗ[ℂ] ℂ} {v : V}

theorem GlobalTheory.CompanionTheory.SatakeStable.coeff_gMat (hU : Unit' ρ B) (hv : ∀ g ∈ integralGL F n, ρ g v = v) (S : Finset (Fin n))
    (c : Pairs S → 𝓀[F]) :
    B v (ρ (gMat S c) v) = B v (ρ (torusPow F n (lamS S)) v) := by sorry
