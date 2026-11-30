-- Prove2me | Theorems.hex_8f.hex_f1.Thm_GlobalTheory_CompanionTheory_ZjScalar_prod_zpow_eq
-- name    : GlobalTheory.CompanionTheory.ZjScalar.prod_zpow_eq
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T05:32:36.079541+00:00
-- url     : https://prove2.me/theorems/8ff11d1f-36c8-59bc-9a2f-479fd24c03c7
-- title:
--   Zj Scalar: prod zpow eq
-- statement:
--   The Zj Scalar construction uses the prod zpow eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LastBlockCentralScalarModulusOne.lean#L19-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LastBlockCentralScalarModulusOne.lean#L19-L24

import Mathlib
import Definitions.hex_62.hex_8c.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_SquareIntegrableTempered_CasselmanCriterion_Zj
import Definitions.hex_9f.hex_41.Def_GroundTheory_AutomorphicForms_SupercuspidalCoefficients
import Definitions.hex_97.hex_2f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LastBlockCentralScalarModulusOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.PRep GlobalTheory.SplitWeil GlobalTheory.SmGL GlobalTheory.LocGL GlobalTheory.JHMult
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.ZjScalar

theorem GlobalTheory.CompanionTheory.ZjScalar.prod_zpow_eq {ι : Type} (s : Finset ι) (x : ℝ) (hx : x ≠ 0) (f : ι → ℤ) :
    ∏ a ∈ s, x ^ f a = x ^ ∑ a ∈ s, f a := by sorry
