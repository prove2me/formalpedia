-- Prove2me | Theorems.hex_80.hex_7c.Thm_BookProof_YangMillsAbelianEsa_ymAbelian_essentiallySelfAdjointOn_core
-- name    : BookProof.YangMillsAbelianEsa.ymAbelian_essentiallySelfAdjointOn_core
-- status  : Proved
-- author  : @leonardopedro
-- created : 2026-10-08T20:35:52.32118+00:00
-- url     : https://prove2.me/theorems/807ce9d1-dffd-4d23-80ab-0a4fdd938d21
-- title:
--   `BookProof.YangMillsAbelianEsa.ymAbelian_essentiallySelfAdjointOn_core` : EssentiallySelfAdjointOn (polyGaussCore (d := 99)) (ymHamiltonian (coreRepPoly 99) 0)
-- statement:
--   Prove the following Lean 4 theorem from `ChapterYangMillsAbelianEsa`.
--
--   `BookProof.YangMillsAbelianEsa.ymAbelian_essentiallySelfAdjointOn_core` : EssentiallySelfAdjointOn (polyGaussCore (d := 99)) (ymHamiltonian (coreRepPoly 99) 0)
--
--   Formalization note: Lean 4 identifier `BookProof.YangMillsAbelianEsa.ymAbelian_essentiallySelfAdjointOn_core`.

-- Generated from ChapterYangMillsAbelianEsa.lean — theorem BookProof.YangMillsAbelianEsa.ymAbelian_essentiallySelfAdjointOn_core
import Definitions.hex_25.hex_74.Def_ChapterFarisLavine
import Definitions.hex_59.hex_de.Def_ChapterNavierStokesDifferentialL2
import Definitions.hex_dd.hex_1e.Def_ChapterHermiteRelativeBound
import Definitions.hex_6d.hex_c3.Def_ChapterStoneBridge
import Definitions.hex_48.hex_6e.Def_ChapterEsaClosureCore
import Definitions.hex_d9.hex_fb.Def_ChapterSirkTrotterKato
import Definitions.hex_ac.hex_ad.Def_ChapterComplexShiftCore
import Definitions.hex_f5.hex_26.Def_ChapterHermiteGalerkinFriedrichs
import Definitions.hex_35.hex_4a.Def_ChapterYangMillsFriedrichs
import Mathlib
import Definitions.hex_55.hex_56.Def_ChapterYangMillsAbelianEsa
import Definitions.hex_46.hex_6a.Def_ChapterFarisLavineCore
import Definitions.hex_7f.hex_85.Def_ChapterFullQuadraticEsa
import Definitions.hex_16.hex_f4.Def_ChapterHermiteProductCore
import Definitions.hex_99.hex_ab.Def_ChapterYangMillsHermite
open BookProof.FullQuadratic
open BookProof.HermiteProductCore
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

theorem BookProof.YangMillsAbelianEsa.ymAbelian_essentiallySelfAdjointOn_core :
    EssentiallySelfAdjointOn (polyGaussCore (d := 99)) (ymHamiltonian (coreRepPoly 99) 0) := by sorry
