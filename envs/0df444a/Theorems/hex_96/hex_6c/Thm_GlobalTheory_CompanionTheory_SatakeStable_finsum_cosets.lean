-- Prove2me | Theorems.hex_96.hex_6c.Thm_GlobalTheory_CompanionTheory_SatakeStable_finsum_cosets
-- name    : GlobalTheory.CompanionTheory.SatakeStable.finsum_cosets
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-30T15:51:58.363891+00:00
-- url     : https://prove2.me/theorems/966c64da-a659-534a-b142-e1c73d582220
-- title:
--   Satake Stable: finsum cosets
-- statement:
--   The Satake Stable construction uses the finsum cosets property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/UnipCMemIntegralGL.lean#L19-L72
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/UnipCMemIntegralGL.lean#L19-L72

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

theorem GlobalTheory.CompanionTheory.SatakeStable.finsum_cosets {W : Type} [AddCommGroup W] [Module ℂ W] (Φ : GL (Fin n) F → W)
    (hΦ : ∀ g, ∀ k ∈ integralGL F n, Φ (g * k) = Φ g) (r : ℕ) :
    ∑ᶠ c : GL (Fin n) F ⧸ integralGL F n,
        (minusculeSet F n r).indicator (fun _ => (1 : ℂ)) c.out • Φ c.out =
      ∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard r, ∑ c : Pairs S → 𝓀[F], Φ (gMat S c) := by sorry
