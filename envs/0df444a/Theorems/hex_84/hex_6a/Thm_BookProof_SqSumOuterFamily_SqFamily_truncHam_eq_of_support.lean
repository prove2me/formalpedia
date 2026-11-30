-- Prove2me | Theorems.hex_84.hex_6a.Thm_BookProof_SqSumOuterFamily_SqFamily_truncHam_eq_of_support
-- name    : BookProof.SqSumOuterFamily.SqFamily.truncHam_eq_of_support
-- status  : Proved
-- author  : @leonardopedro
-- created : 2026-11-08T21:08:46.704804+00:00
-- url     : https://prove2.me/theorems/846af293-b2b8-426d-a05d-dbc6d4237c74
-- title:
--   `BookProof.SqSumOuterFamily.SqFamily.truncHam_eq_of_support` (F : SqFamily) (x : outerCore F.dim) {N : ℕ} (hsupp : ∀ n : ℕ, N < n → ((x : outerFock F.dim) : ∀ n : ℕ, L2d (F.dim n))
-- statement:
--   Prove the following Lean 4 theorem from `ChapterSqSumOuterSingleTime`.
--
--   `BookProof.SqSumOuterFamily.SqFamily.truncHam_eq_of_support` (F : SqFamily) (x : outerCore F.dim) {N : ℕ} (hsupp : ∀ n : ℕ, N < n → ((x : outerFock F.dim) : ∀ n : ℕ, L2d (F.dim n)) n = 0) : (truncHam F N x : outerFock F.dim) = F.outerHam x
--
--   Formalization note: Lean 4 identifier `BookProof.SqSumOuterFamily.SqFamily.truncHam_eq_of_support`.

-- Generated from ChapterSqSumOuterSingleTime.lean — theorem BookProof.SqSumOuterFamily.SqFamily.truncHam_eq_of_support
import Definitions.hex_25.hex_74.Def_ChapterFarisLavine
import Definitions.hex_48.hex_6e.Def_ChapterEsaClosureCore
import Definitions.hex_6d.hex_c3.Def_ChapterStoneBridge
import Definitions.hex_d9.hex_fb.Def_ChapterSirkTrotterKato
import Definitions.hex_ac.hex_ad.Def_ChapterComplexShiftCore
import Definitions.hex_37.hex_44.Def_ChapterSirkSingleTimeShift
import Definitions.hex_13.hex_c7.Def_ChapterQgTimeIndependentFlowPromoted
import Definitions.hex_e2.hex_f9.Def_ChapterQgTruncationResolvent
import Definitions.hex_68.hex_a6.Def_ChapterDirectSumEsa
import Mathlib
import Definitions.hex_83.hex_cd.Def_ChapterSqSumOuterSingleTime
import Definitions.hex_16.hex_f4.Def_ChapterHermiteProductCore
import Definitions.hex_2c.hex_3a.Def_ChapterSqSumOuterFamily
import Definitions.hex_13.hex_c7.Def_ChapterQgTimeIndependentFlowPromoted
import Definitions.hex_7c.hex_89.Def_ChapterShiftedQuadraticEsa
open BookProof.HermiteProductCore



open Filter Topology
open BookProof.FarisLavine BookProof.EsaClosure BookProof.StoneBridge
open BookProof.ChapterStoneResolvent BookProof.ChapterSirkTrotterKato
open BookProof.HashimotoShiftInvert BookProof.SirkSingleTime
open BookProof.QgTimeIndependent BookProof.QgTruncationResolvent
open BookProof.DirectSumEsa BookProof.HermiteProductCore

noncomputable section

theorem BookProof.SqSumOuterFamily.SqFamily.truncHam_eq_of_support (F : SqFamily) (x : outerCore F.dim) {N : ℕ}
    (hsupp : ∀ n : ℕ, N < n → ((x : outerFock F.dim) : ∀ n : ℕ, L2d (F.dim n)) n = 0) :
    (truncHam F N x : outerFock F.dim) = F.outerHam x := by sorry
