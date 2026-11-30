-- Prove2me | Theorems.hex_ce.hex_58.Thm_BookProof_QgCouplingDGammaSum_isHermCol_diagCol
-- name    : BookProof.QgCouplingDGammaSum.isHermCol_diagCol
-- status  : Proved
-- author  : @leonardopedro
-- created : 2026-10-10T10:19:45.755988+00:00
-- url     : https://prove2.me/theorems/ce587164-1d9d-41ce-aa65-9c50be0ab948
-- title:
--   `BookProof.QgCouplingDGammaSum.isHermCol_diagCol` (lam : ℕ → ℝ) : IsHermCol (diagCol lam)
-- statement:
--   Prove the following Lean 4 theorem from `ChapterQgCouplingDGammaSum`.
--
--   `BookProof.QgCouplingDGammaSum.isHermCol_diagCol` (lam : ℕ → ℝ) : IsHermCol (diagCol lam)
--
--   Formalization note: Lean 4 identifier `BookProof.QgCouplingDGammaSum.isHermCol_diagCol`.

-- Generated from ChapterQgCouplingDGammaSum.lean — theorem BookProof.QgCouplingDGammaSum.isHermCol_diagCol
import Definitions.hex_5e.hex_87.Def_ChapterNavierStokesAffineFiberEsa
import Definitions.hex_33.hex_65.Def_ChapterNavierStokesIkebeKato
import Definitions.hex_25.hex_74.Def_ChapterFarisLavine
import Definitions.hex_ee.hex_86.Def_ChapterFriedrichsExtension
import Definitions.hex_35.hex_4a.Def_ChapterYangMillsFriedrichs
import Mathlib
import Definitions.hex_4a.hex_92.Def_ChapterQgCouplingDGammaSum
import Definitions.hex_3e.hex_5c.Def_ChapterFockOneParticleGap
import Definitions.hex_4c.hex_01.Def_ChapterFockSecondQuantization
open BookProof.FockOneParticleGap
open BookProof.FockSecondQuantization
open BookProof.QgCouplingDGammaSum



open BookProof.FockSecondQuantization
open BookProof.NavierStokesFlow BookProof.NavierStokesFlow.IkebeKato
open BookProof.FarisLavine BookProof.FriedrichsExtension BookProof.YangMillsFriedrichs

noncomputable section

variable {ι : Type*}

theorem BookProof.QgCouplingDGammaSum.isHermCol_diagCol (lam : ℕ → ℝ) : IsHermCol (diagCol lam) := by sorry
