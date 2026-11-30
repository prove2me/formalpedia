-- Prove2me | Theorems.hex_72.hex_2e.Thm_GlobalTheory_CompanionTheory_SatakeStable_coeff_compl
-- name    : GlobalTheory.CompanionTheory.SatakeStable.coeff_compl
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-30T15:51:59.16316+00:00
-- url     : https://prove2.me/theorems/722e2c05-ad5d-5e5c-8735-ba76cb9a83ed
-- title:
--   Satake Stable: coeff compl
-- statement:
--   The Satake Stable construction uses the coeff compl property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/UnipCMemIntegralGL.lean#L236-L256
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/UnipCMemIntegralGL.lean#L236-L256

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

theorem GlobalTheory.CompanionTheory.SatakeStable.coeff_compl {z : Fin n → ℂˣ} (hU : Unit' ρ B) (hH : Heig ρ v z) (S : Finset (Fin n)) :
    B v (ρ (torusPow F n (lamS Sᶜ)) v) =
      evalAt z (esymmL n n) * starRingEnd ℂ (B v (ρ (torusPow F n (lamS S)) v)) := by sorry
