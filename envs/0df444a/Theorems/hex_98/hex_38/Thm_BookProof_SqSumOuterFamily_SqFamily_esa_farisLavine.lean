-- Prove2me | Theorems.hex_98.hex_38.Thm_BookProof_SqSumOuterFamily_SqFamily_esa_farisLavine
-- name    : BookProof.SqSumOuterFamily.SqFamily.esa_farisLavine
-- status  : Proved
-- author  : @leonardopedro
-- created : 2026-11-04T22:58:12.954878+00:00
-- url     : https://prove2.me/theorems/9838a555-dad3-4516-a503-940648f01fc0
-- title:
--   `BookProof.SqSumOuterFamily.SqFamily.esa_farisLavine` : EssentiallySelfAdjointOn (outerFriedDom F.dim) (dsFibOp (fun n : ℕ => harmFried (F.dim n)) F.secExt F.flK F.secExt_rel) ∧ ∀
-- statement:
--   Prove the following Lean 4 theorem from `ChapterSqSumOuterFamily`.
--
--   `BookProof.SqSumOuterFamily.SqFamily.esa_farisLavine` : EssentiallySelfAdjointOn (outerFriedDom F.dim) (dsFibOp (fun n : ℕ => harmFried (F.dim n)) F.secExt F.flK F.secExt_rel) ∧ ∀ x : outerCore F.dim, ∃ h : (x : outerFock F.dim) ∈ outerFriedDom F.dim, dsFibOp (fun n : ℕ => harmFried (F.dim n)) F.secExt F.flK F.secExt_rel ⟨(x : outerFock F.dim), h⟩ = F.outerHam x
--
--   Formalization note: Lean 4 identifier `BookProof.SqSumOuterFamily.SqFamily.esa_farisLavine`.

-- Generated from ChapterSqSumOuterFamily.lean — theorem BookProof.SqSumOuterFamily.SqFamily.esa_farisLavine
import Definitions.hex_1b.hex_be.Def_ChapterHermiteProductBasis
import Definitions.hex_db.hex_82.Def_ChapterQgHermiteOscillatorEsa
import Definitions.hex_25.hex_74.Def_ChapterFarisLavine
import Definitions.hex_ce.hex_eb.Def_ChapterQgOuterFockEsa
import Definitions.hex_de.hex_d9.Def_ChapterQgOuterFockCoreFL
import Definitions.hex_15.hex_b3.Def_ChapterQgOuterFockFullFL
import Definitions.hex_7b.hex_64.Def_ChapterGaussCoreQuadBounds
import Definitions.hex_92.hex_6c.Def_ChapterSqSumFarisLavine
import Mathlib
import Definitions.hex_2c.hex_3a.Def_ChapterSqSumOuterFamily
import Definitions.hex_68.hex_a6.Def_ChapterDirectSumEsa
import Definitions.hex_46.hex_6a.Def_ChapterFarisLavineCore
import Definitions.hex_16.hex_f4.Def_ChapterHermiteProductCore
import Definitions.hex_83.hex_e3.Def_ChapterQgOuterFockFarisLavine
import Definitions.hex_e7.hex_ed.Def_ChapterBddBelowFiberSumEsa
import Definitions.hex_16.hex_45.Def_ChapterLeafGaps
import Definitions.hex_06.hex_6a.Def_ChapterQgOuterFockInteractionFL
open BookProof.DirectSumEsa
open BookProof.HermiteProductCore
open BookProof.QgOuterFockFL



open Finset MvPolynomial
open BookProof.HermiteProductCore BookProof.HermiteProductBasis
open BookProof.QgHermiteOscillator BookProof.FarisLavine
open BookProof.DirectSumEsa
open BookProof.QgOuterFock BookProof.QgOuterFockFL BookProof.QgOuterFockCoreFL
open BookProof.QgOuterFockFullFL
open BookProof.GaussCoreQuadBounds BookProof.SqSumFarisLavine
open BookProof.SqSumOuterFamily

noncomputable section

variable (dim : ℕ → ℕ)
variable (F : SqFamily)

theorem BookProof.SqSumOuterFamily.SqFamily.esa_farisLavine :
    EssentiallySelfAdjointOn (outerFriedDom F.dim)
        (dsFibOp (fun n : ℕ => harmFried (F.dim n)) F.secExt F.flK F.secExt_rel) ∧
      ∀ x : outerCore F.dim, ∃ h : (x : outerFock F.dim) ∈ outerFriedDom F.dim,
        dsFibOp (fun n : ℕ => harmFried (F.dim n)) F.secExt F.flK F.secExt_rel
            ⟨(x : outerFock F.dim), h⟩ = F.outerHam x := by sorry
