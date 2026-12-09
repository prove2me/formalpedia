-- Prove2me | Theorems.hex_5c.hex_ab.Thm_GlobalTheory_CompanionTheory_MixZ_multicone_of_isUnder
-- name    : GlobalTheory.CompanionTheory.MixZ.multicone_of_isUnder
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-09T18:12:39.557792+00:00
-- url     : https://prove2.me/theorems/5cab4fed-43a6-524c-bf3c-fd20bee0972f
-- title:
--   Mix Z: multicone of is Under
-- statement:
--   The Mix Z construction uses the multicone of is Under property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/MixedCycleReadCombination.lean#L24-L27
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/MixedCycleReadCombination.lean#L24-L27

import Mathlib
import Definitions.hex_fa.hex_0c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsSmoothHermCombLine
import Definitions.hex_65.hex_ee.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HermRepTensorProduct
import Definitions.hex_e6.hex_97.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HermRepDualInverse
import Definitions.hex_f5.hex_8f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HermRepTensorPower
import Definitions.hex_a7.hex_07.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HermRepTrivialLineBundle
import Definitions.hex_c9.hex_04.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MixedCycleReadCombination
import Theorems.hex_e0.hex_0f.Thm_P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_HeightsSet_powLine_a_f9bfe1b1482d
import Theorems.hex_10.hex_a4.Thm_ReciprocityTheory_L2DbarEstimates_Y_hy

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry Limits TopologicalSpace MvPolynomial
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.AbLaw GlobalTheory.CechPic GlobalTheory.ProjSpace GlobalTheory.CxPts GlobalTheory.Cartier GlobalTheory.ArInt
open GroundTheory.Arith.SchemeCoh GroundTheory.Arith.SchemeCoh.ProjSpace
open GlobalTheory.ArithmeticHeightTower GlobalTheory.CompanionTheory.MPDict
open GlobalTheory
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.MixZ
open GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.HeightsSet (powLine powLine_a)
open ReciprocityTheory.ChartRestriction.G.Geo (HermLine)
variable {m : ℕ} {n : Fin (m + 1) → ℕ}

theorem GlobalTheory.CompanionTheory.MixZ.multicone_of_isUnder {U : (MP ℤ m n).Opens} {c : ∀ k, Bk n k} {y : CxPts (mpStr ℤ m n) σ₀}
    {z : (Σ k, Bk n k) → ℂ} (hz : IsUnder y z) (hy : y ∈ ptsIn (mpStr ℤ m n) σ₀ (U ⊓ mchart c)) :
    ∀ k, ∃ i, z ⟨k, i⟩ ≠ 0 := by sorry
