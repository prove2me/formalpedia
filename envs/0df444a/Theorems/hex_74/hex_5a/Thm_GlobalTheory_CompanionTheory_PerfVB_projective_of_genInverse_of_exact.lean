-- Prove2me | Theorems.hex_74.hex_5a.Thm_GlobalTheory_CompanionTheory_PerfVB_projective_of_genInverse_of_exact
-- name    : GlobalTheory.CompanionTheory.PerfVB.projective_of_genInverse_of_exact
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-10T13:24:25.782725+00:00
-- url     : https://prove2.me/theorems/745a2258-8642-5ed3-bbff-f3a78681ad9a
-- title:
--   Perf VB: projective of gen Inverse of exact
-- statement:
--   The Perf VB construction uses the projective of gen Inverse of exact property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LocalSplittingGlobalGeneralizedInverse.lean#L9-L27
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LocalSplittingGlobalGeneralizedInverse.lean#L9-L27

import Mathlib
import Definitions.hex_78.hex_83.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LiftSemiTmul
import Definitions.hex_ad.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_ExactAndKerBaseChangeOfForallResidueField
import Definitions.hex_2f.hex_c6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LocalSplittingGlobalGeneralizedInverse
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry TensorProduct Opposite MonoidalCategory CartesianMonoidalCategory MonObj ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CatCoh GlobalTheory.Cris GlobalTheory.CechDR MainStatements.Hodge GlobalTheory.CompanionTheory.PerfVB
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.PerfVB

theorem GlobalTheory.CompanionTheory.PerfVB.projective_of_genInverse_of_exact {S P Q T : Type} [CommRing S]
    [AddCommGroup P] [Module S P] [AddCommGroup Q] [Module S Q] [Module.Projective S Q]
    [AddCommGroup T] [Module S T] (f : P →ₗ[S] Q) (g : Q →ₗ[S] T) (s : Q →ₗ[S] P)
    (hs : f ∘ₗ s ∘ₗ f = f) (hex : Function.Exact f g) (hg : Function.Surjective g) :
    Module.Projective S T := by sorry
