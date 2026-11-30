-- Prove2me | Theorems.hex_54.hex_94.Thm_GlobalTheory_CompanionTheory_AlmostFinite_BS_of_pow
-- name    : GlobalTheory.CompanionTheory.AlmostFinite.BS.of_pow
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T19:43:23.71073+00:00
-- url     : https://prove2.me/theorems/5494382a-8665-4486-9482-05f3a2b3bdae
-- title:
--   BS: of pow
-- statement:
--   The BS construction uses the of pow property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/AlmostFiniteModuleBoundedTorsion.lean#L16-L18
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/AlmostFiniteModuleBoundedTorsion.lean#L16-L18

import Mathlib
import Definitions.hex_4a.hex_65.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_InclStd
import Definitions.hex_a5.hex_5d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AlmostFiniteModuleBoundedTorsion
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory AlgebraicGeometry TensorProduct GlobalTheory.LogCris DividedPowers CrystallineSemistableComparison CrystallineSemistableComparison.Pb
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.AlmostFinite
universe w
variable {R : Type} [CommRing R]

theorem GlobalTheory.CompanionTheory.AlmostFinite.BS.of_pow {c : R} {M : Type w} [AddCommGroup M] [Module R M] (k : ℕ)
    (h : ∀ x : M, c ^ k • x = 0) : BS c M := by sorry
