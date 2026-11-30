-- Prove2me | Theorems.hex_5b.hex_b3.Thm_BookProof_YangMillsAbelianEsa_ymAbelianPoly_apply
-- name    : BookProof.YangMillsAbelianEsa.ymAbelianPoly_apply
-- status  : Proved
-- author  : @leonardopedro
-- created : 2026-10-11T20:41:31.268075+00:00
-- url     : https://prove2.me/theorems/5bb3a441-1171-4704-97d6-53e7b56d45bf
-- title:
--   `BookProof.YangMillsAbelianEsa.ymAbelianPoly_apply` (p : MvPolynomial (Fin 99) ℂ) : ymAbelianPoly p = ((1 / 2 : ℝ) : ℂ) • ((∑ m : Fin 24, YangMillsHermite.momOp (ymMomIdx m) (YangM
-- statement:
--   Prove the following Lean 4 theorem from `ChapterYangMillsAbelianEsa`.
--
--   `BookProof.YangMillsAbelianEsa.ymAbelianPoly_apply` (p : MvPolynomial (Fin 99) ℂ) : ymAbelianPoly p = ((1 / 2 : ℝ) : ℂ) • ((∑ m : Fin 24, YangMillsHermite.momOp (ymMomIdx m) (YangMillsHermite.momOp (ymMomIdx m) p)) + ∑ m : Fin 24, mulOp (magPoly 0 (decodeSpace m) (decodeColor m)) (mulOp (magPoly 0 (decodeSpace m) (decodeColor m)) p))
--
--   Formalization note: Lean 4 identifier `BookProof.YangMillsAbelianEsa.ymAbelianPoly_apply`.

-- Generated from ChapterYangMillsAbelianEsa.lean — theorem BookProof.YangMillsAbelianEsa.ymAbelianPoly_apply
import Definitions.hex_16.hex_f4.Def_ChapterHermiteProductCore
import Definitions.hex_25.hex_74.Def_ChapterFarisLavine
import Definitions.hex_dd.hex_1e.Def_ChapterHermiteRelativeBound
import Definitions.hex_7f.hex_85.Def_ChapterFullQuadraticEsa
import Definitions.hex_6d.hex_c3.Def_ChapterStoneBridge
import Definitions.hex_48.hex_6e.Def_ChapterEsaClosureCore
import Definitions.hex_d9.hex_fb.Def_ChapterSirkTrotterKato
import Definitions.hex_ac.hex_ad.Def_ChapterComplexShiftCore
import Definitions.hex_f5.hex_26.Def_ChapterHermiteGalerkinFriedrichs
import Definitions.hex_35.hex_4a.Def_ChapterYangMillsFriedrichs
import Mathlib
import Definitions.hex_55.hex_56.Def_ChapterYangMillsAbelianEsa
import Definitions.hex_b1.hex_5d.Def_ChapterF7
import Definitions.hex_59.hex_de.Def_ChapterNavierStokesDifferentialL2
import Definitions.hex_99.hex_ab.Def_ChapterYangMillsHermite
open BookProof.ChapterF7
open BookProof.NavierStokesFlow.DifferentialL2
open BookProof.YangMillsHermite
open BookProof.YangMillsAbelianEsa



open Finset MvPolynomial
open BookProof.HermiteProductCore BookProof.YangMillsHermite
open BookProof.FarisLavine
open BookProof.NavierStokesFlow.DifferentialL2
open BookProof.HermiteRelative
open BookProof.FullQuadratic
open BookProof.StoneBridge BookProof.EsaClosure BookProof.ChapterStoneResolvent
open BookProof.HashimotoShiftInvert BookProof.HermiteGalerkin BookProof.YangMillsFriedrichs

noncomputable section

theorem BookProof.YangMillsAbelianEsa.ymAbelianPoly_apply (p : MvPolynomial (Fin 99) ℂ) :
    ymAbelianPoly p
      = ((1 / 2 : ℝ) : ℂ)
        • ((∑ m : Fin 24,
              YangMillsHermite.momOp (ymMomIdx m) (YangMillsHermite.momOp (ymMomIdx m) p))
            + ∑ m : Fin 24, mulOp (magPoly 0 (decodeSpace m) (decodeColor m))
                (mulOp (magPoly 0 (decodeSpace m) (decodeColor m)) p)) := by sorry
