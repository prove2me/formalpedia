-- Prove2me | Theorems.hex_63.hex_d8.Thm_BookProof_YangMillsAbelianEsa_pgLp_eq_pgMap
-- name    : BookProof.YangMillsAbelianEsa.pgLp_eq_pgMap
-- status  : Proved
-- author  : @leonardopedro
-- created : 2026-10-10T18:33:09.692487+00:00
-- url     : https://prove2.me/theorems/63d85d71-930a-4c95-be98-9683b087362f
-- title:
--   `BookProof.YangMillsAbelianEsa.pgLp_eq_pgMap` (p : MvPolynomial (Fin 99) ℂ) : pgLp p = pgMap (d := 99) p
-- statement:
--   Prove the following Lean 4 theorem from `ChapterYangMillsAbelianEsa`.
--
--   `BookProof.YangMillsAbelianEsa.pgLp_eq_pgMap` (p : MvPolynomial (Fin 99) ℂ) : pgLp p = pgMap (d := 99) p
--
--   Formalization note: Lean 4 identifier `BookProof.YangMillsAbelianEsa.pgLp_eq_pgMap`.

-- Generated from ChapterYangMillsAbelianEsa.lean — theorem BookProof.YangMillsAbelianEsa.pgLp_eq_pgMap
import Definitions.hex_99.hex_ab.Def_ChapterYangMillsHermite
import Definitions.hex_25.hex_74.Def_ChapterFarisLavine
import Definitions.hex_59.hex_de.Def_ChapterNavierStokesDifferentialL2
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
import Definitions.hex_16.hex_f4.Def_ChapterHermiteProductCore
open BookProof.HermiteProductCore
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

theorem BookProof.YangMillsAbelianEsa.pgLp_eq_pgMap (p : MvPolynomial (Fin 99) ℂ) : pgLp p = pgMap (d := 99) p := by sorry
