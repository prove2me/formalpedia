-- Prove2me | Theorems.hex_bf.hex_66.Thm_BookProof_QgCouplingDGammaSum_dGammaOp_diagCol_eq
-- name    : BookProof.QgCouplingDGammaSum.dGammaOp_diagCol_eq
-- status  : Proved
-- author  : @leonardopedro
-- created : 2026-10-11T19:45:40.560292+00:00
-- url     : https://prove2.me/theorems/bf664ed7-faac-468b-ba8b-a261a5d8c04f
-- title:
--   `BookProof.QgCouplingDGammaSum.dGammaOp_diagCol_eq` (lam : ℕ → ℝ) : dGammaOp (diagCol lam) = (diagMax (occEnergy lam)).comp (Submodule.inclusion (finiteModes_le_maxDom (occEnergy l
-- statement:
--   Prove the following Lean 4 theorem from `ChapterQgCouplingDGammaSum`.
--
--   `BookProof.QgCouplingDGammaSum.dGammaOp_diagCol_eq` (lam : ℕ → ℝ) : dGammaOp (diagCol lam) = (diagMax (occEnergy lam)).comp (Submodule.inclusion (finiteModes_le_maxDom (occEnergy lam)))
--
--   Formalization note: Lean 4 identifier `BookProof.QgCouplingDGammaSum.dGammaOp_diagCol_eq`.

-- Generated from ChapterQgCouplingDGammaSum.lean — theorem BookProof.QgCouplingDGammaSum.dGammaOp_diagCol_eq
import Definitions.hex_5e.hex_87.Def_ChapterNavierStokesAffineFiberEsa
import Definitions.hex_25.hex_74.Def_ChapterFarisLavine
import Definitions.hex_ee.hex_86.Def_ChapterFriedrichsExtension
import Definitions.hex_35.hex_4a.Def_ChapterYangMillsFriedrichs
import Mathlib
import Definitions.hex_4a.hex_92.Def_ChapterQgCouplingDGammaSum
import Definitions.hex_3e.hex_5c.Def_ChapterFockOneParticleGap
import Definitions.hex_4c.hex_01.Def_ChapterFockSecondQuantization
import Definitions.hex_4a.hex_79.Def_ChapterNavierStokesEsa
import Definitions.hex_33.hex_65.Def_ChapterNavierStokesIkebeKato
open BookProof.FockOneParticleGap
open BookProof.FockSecondQuantization
open BookProof.NavierStokesFlow.IkebeKato
open BookProof.QgCouplingDGammaSum



open BookProof.FockSecondQuantization
open BookProof.NavierStokesFlow BookProof.NavierStokesFlow.IkebeKato
open BookProof.FarisLavine BookProof.FriedrichsExtension BookProof.YangMillsFriedrichs

noncomputable section

variable {ι : Type*}

theorem BookProof.QgCouplingDGammaSum.dGammaOp_diagCol_eq (lam : ℕ → ℝ) :
    dGammaOp (diagCol lam)
      = (diagMax (occEnergy lam)).comp
          (Submodule.inclusion (finiteModes_le_maxDom (occEnergy lam))) := by sorry
