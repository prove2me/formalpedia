-- Prove2me | Theorems.hex_c6.hex_c9.Thm_GlobalTheory_CompanionTheory_SatakeBessel_dg_mem_integralGL
-- name    : GlobalTheory.CompanionTheory.SatakeBessel.dg_mem_integralGL
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-30T15:52:00.353505+00:00
-- url     : https://prove2.me/theorems/c6c901da-d8d1-52c5-9677-e37bcea83f6c
-- title:
--   Satake Bessel: dg mem integral GL
-- statement:
--   The Satake Bessel construction uses the dg mem integral GL property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ExistsUnitOfOneAdd.lean#L100-L110
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ExistsUnitOfOneAdd.lean#L100-L110

import Mathlib
import Definitions.hex_18.hex_02.Def_Development_WeilBound_CoreStatements_PublishedTheorems_JacquetShalikaBound_FormQuasiInvariantMirabolic
import Definitions.hex_d9.hex_de.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsUnitOfOneAdd
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix GroundTheory.Automorphic GroundTheory.Automorphic.GLnLocal GroundTheory.Automorphic.Iwasawa
  GroundTheory.Automorphic.Spherical PositivityTheory.JacquetShalikaLocal
open scoped ValuativeRel
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SatakeBessel
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {n : ℕ}

theorem GlobalTheory.CompanionTheory.SatakeBessel.dg_mem_integralGL (i₀ : Fin n) (e : (𝒪[F])ˣ) :
    (dg i₀ (Units.map (𝒪[F]).subtype.toMonoidHom e) : GL (Fin n) F) ∈ integralGL F n := by sorry
