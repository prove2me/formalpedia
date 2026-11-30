-- Prove2me | Theorems.hex_ca.hex_3d.Thm_BookProof_QgCouplingDGammaSum_creVec_eq_sum
-- name    : BookProof.QgCouplingDGammaSum.creVec_eq_sum
-- status  : Proved
-- author  : @leonardopedro
-- created : 2026-10-10T10:16:25.87398+00:00
-- url     : https://prove2.me/theorems/ca3daeac-5933-49a5-8335-4b33117d6ea0
-- title:
--   `BookProof.QgCouplingDGammaSum.creVec_eq_sum` {v : ℕ →₀ ℂ} {L : Finset ℕ} (hL : v.support ⊆ L) (x : FockAlg) : creVec v x = ∑ j ∈ L, v j • creA j x
-- statement:
--   Prove the following Lean 4 theorem from `ChapterQgCouplingDGammaSum`.
--
--   `BookProof.QgCouplingDGammaSum.creVec_eq_sum` {v : ℕ →₀ ℂ} {L : Finset ℕ} (hL : v.support ⊆ L) (x : FockAlg) : creVec v x = ∑ j ∈ L, v j • creA j x
--
--   Formalization note: Lean 4 identifier `BookProof.QgCouplingDGammaSum.creVec_eq_sum`.

-- Generated from ChapterQgCouplingDGammaSum.lean — theorem BookProof.QgCouplingDGammaSum.creVec_eq_sum
import Definitions.hex_5e.hex_87.Def_ChapterNavierStokesAffineFiberEsa
import Definitions.hex_33.hex_65.Def_ChapterNavierStokesIkebeKato
import Definitions.hex_25.hex_74.Def_ChapterFarisLavine
import Definitions.hex_ee.hex_86.Def_ChapterFriedrichsExtension
import Definitions.hex_35.hex_4a.Def_ChapterYangMillsFriedrichs
import Mathlib
import Definitions.hex_4a.hex_92.Def_ChapterQgCouplingDGammaSum
import Definitions.hex_4c.hex_01.Def_ChapterFockSecondQuantization
open BookProof.FockSecondQuantization
open BookProof.QgCouplingDGammaSum



open BookProof.FockSecondQuantization
open BookProof.NavierStokesFlow BookProof.NavierStokesFlow.IkebeKato
open BookProof.FarisLavine BookProof.FriedrichsExtension BookProof.YangMillsFriedrichs

noncomputable section

variable {ι : Type*}

theorem BookProof.QgCouplingDGammaSum.creVec_eq_sum {v : ℕ →₀ ℂ} {L : Finset ℕ} (hL : v.support ⊆ L) (x : FockAlg) :
    creVec v x = ∑ j ∈ L, v j • creA j x := by sorry
