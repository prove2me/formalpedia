-- Prove2me | Theorems.hex_a3.hex_84.Thm_GlobalTheory_BK_IntegralLeftInverseExactTriple_smul_one_mem
-- name    : GlobalTheory.BK.IntegralLeftInverseExactTriple.smul_one_mem
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T12:58:14.85423+00:00
-- url     : https://prove2.me/theorems/a3843930-794f-4eca-8a09-8af49103a954
-- title:
--   Integral Left Inverse Exact Triple: smul one mem
-- statement:
--   The Integral Left Inverse Exact Triple construction uses the smul one mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsIntegralLeftInverseOfPhiModuleExactTriple.lean#L27-L33
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsIntegralLeftInverseOfPhiModuleExactTriple.lean#L27-L33

import Mathlib
import Definitions.hex_39.hex_4b.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ExistsAlgebraMapEqRoot
import Definitions.hex_31.hex_df.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsIntegralLeftInverseOfPhiModuleExactTriple
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PowerSeries GlobalTheory.BK Matrix
open GlobalTheory GlobalTheory.BK GlobalTheory.BK.IntegralLeftInverseExactTriple
variable {O K : Type} [CommRing O] [NormedField K] [IsUltrametricDist K] [Algebra O K]
  [IsUnitBall O K] {l e a : ℕ} [Fact l.Prime] {ι κ : Type} [Fintype ι] [DecidableEq ι]
  [Fintype κ] [DecidableEq κ]

theorem GlobalTheory.BK.IntegralLeftInverseExactTriple.smul_one_mem (ν : Type) [Fintype ν] [DecidableEq ν] (n : ℕ) (i j : ν) :
    (((l : K) ^ n) • (1 : Matrix ν ν K⟦X⟧)) i j ∈ A O K := by sorry
