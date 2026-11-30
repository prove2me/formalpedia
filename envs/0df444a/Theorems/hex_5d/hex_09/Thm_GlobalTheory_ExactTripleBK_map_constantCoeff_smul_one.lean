-- Prove2me | Theorems.hex_5d.hex_09.Thm_GlobalTheory_ExactTripleBK_map_constantCoeff_smul_one
-- name    : GlobalTheory.ExactTripleBK.map_constantCoeff_smul_one
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T17:09:31.037946+00:00
-- url     : https://prove2.me/theorems/5d095005-7cbb-5afa-8768-a1ffd6bcdbbe
-- title:
--   Exact Triple BK: map constant Coeff smul one
-- statement:
--   The Exact Triple BK construction uses the map constant Coeff smul one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/BreuilKisinExactTripleJumpsCharactersLift.lean#L50-L54
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/BreuilKisinExactTripleJumpsCharactersLift.lean#L50-L54

import Definitions.hex_39.hex_4b.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ExistsAlgebraMapEqRoot
import Definitions.hex_e9.hex_98.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsPrimePowSmulMemRangeOfFiniteLengthCokerStatement
import Definitions.hex_8a.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsIntegralLeftInverseOfPhiModuleExactTripleStatement
import Definitions.hex_bf.hex_73.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_BreuilKisinJumpsSubsetOfSplitMonoStatement
import Definitions.hex_19.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_BreuilKisinExactTripleJumpsCharactersLift
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PowerSeries GlobalTheory.BK Matrix
open GlobalTheory GlobalTheory.ExactTripleBK
variable {O K : Type} [CommRing O] [NormedField K] [IsUltrametricDist K] [CompleteSpace K] [Algebra O K]
  [IsUnitBall O K] {l e a : ℕ} [Fact l.Prime] [NormedAlgebra ℚ_[l] K] [NeZero e] [NeZero a]
  [TameDescentExponentData K l e a] {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

theorem GlobalTheory.ExactTripleBK.map_constantCoeff_smul_one (c : K) :
    (c • (1 : Matrix ι ι K⟦X⟧)).map constantCoeff = c • (1 : Matrix ι ι K) := by sorry
