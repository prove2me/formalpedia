-- Prove2me | Theorems.hex_87.hex_85.Thm_BookProof_FiniteSectionSingleTime_inner_basisVec_prime
-- name    : BookProof.FiniteSectionSingleTime.inner_basisVec_prime
-- status  : Proved
-- author  : @leonardopedro
-- created : 2026-11-08T20:43:00.543334+00:00
-- url     : https://prove2.me/theorems/87855495-cf1f-4663-9c89-5c950e1427ac
-- title:
--   BookProof.FiniteSectionSingleTime.inner_basisVec'
-- statement:
--   BookProof.FiniteSectionSingleTime.inner_basisVec'

-- Generated from ChapterFiniteSectionSingleTime.lean — theorem BookProof.FiniteSectionSingleTime.inner_basisVec'
import Definitions.hex_d9.hex_fb.Def_ChapterSirkTrotterKato
import Definitions.hex_25.hex_74.Def_ChapterFarisLavine
import Definitions.hex_48.hex_6e.Def_ChapterEsaClosureCore
import Definitions.hex_6d.hex_c3.Def_ChapterStoneBridge
import Definitions.hex_e2.hex_f9.Def_ChapterQgTruncationResolvent
import Definitions.hex_37.hex_44.Def_ChapterSirkSingleTimeShift
import Definitions.hex_13.hex_c7.Def_ChapterQgTimeIndependentFlowPromoted
import Definitions.hex_ac.hex_ad.Def_ChapterComplexShiftCore
import Definitions.hex_5e.hex_87.Def_ChapterNavierStokesAffineFiberEsa
import Mathlib
import Definitions.hex_26.hex_ed.Def_ChapterFiniteSectionSingleTime
import Definitions.hex_4a.hex_df.Def_ChapterE4
import Definitions.hex_33.hex_65.Def_ChapterNavierStokesIkebeKato
import Definitions.hex_4a.hex_df.Def_ChapterE4
import Definitions.hex_33.hex_65.Def_ChapterNavierStokesIkebeKato
import Definitions.hex_07.hex_1b.Def_ChapterQymTimeIndependentFlow
open BookProof.ChapterE4
open BookProof.NavierStokesFlow.IkebeKato
open BookProof.FiniteSectionSingleTime


open scoped InnerProductSpace


open Filter Topology
open BookProof.ChapterStoneResolvent BookProof.ChapterSirkTrotterKato
open BookProof.FarisLavine BookProof.EsaClosure BookProof.StoneBridge
open BookProof.QgTruncationResolvent BookProof.SirkSingleTime BookProof.QgTimeIndependent
open BookProof.HashimotoShiftInvert
open BookProof.NavierStokesFlow BookProof.NavierStokesFlow.IkebeKato

noncomputable section

variable {ι : Type*} [DecidableEq ι]

theorem BookProof.FiniteSectionSingleTime.inner_basisVec_prime (k : ι) (y : L2I ι) :
    (inner ℂ y (basisVec k) : ℂ) = (starRingEnd ℂ) ((y : ι → ℂ) k) := by sorry
