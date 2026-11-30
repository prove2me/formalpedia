-- Prove2me | Theorems.hex_a0.hex_5d.Thm_P2M_GlobalTheory_BK_FilAn_Ezpow_zero__06c5a2786260
-- name    : P2M_GlobalTheory_BK_FilAn_Ezpow_zero__06c5a2786260
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T13:27:16.6061+00:00
-- url     : https://prove2.me/theorems/a05d2674-12e0-4d42-8c9b-c177172c1b73
-- title:
--   P2 M Global Theory BK Fil An Ezpow zero  06c5a2786260: P2 M Global Theory BK Fil An Ezpow zero  06c5a2786260
-- statement:
--   The P2 M Global Theory BK Fil An Ezpow zero  06c5a2786260 construction uses the P2 M Global Theory BK Fil An Ezpow zero  06c5a2786260 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/MemAnalyticFiltrationIffLatticeFiltrationAdd.lean#L38-L39
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/MemAnalyticFiltrationIffLatticeFiltrationAdd.lean#L38-L39

import Mathlib
import Definitions.hex_93.hex_3a.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_ImagePolynomialAction
import Definitions.hex_70.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MemAnalyticFiltrationIffLatticeFiltrationAdd
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PowerSeries Matrix
open GlobalTheory GlobalTheory.BK GlobalTheory.BK.FilAn
variable {O K : Type} [CommRing O] [NormedField K] [IsUltrametricDist K] [CompleteSpace K] [Algebra O K]
  [IsUnitBall O K] {l e a : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] [Fact l.Prime]
  [NormedAlgebra ℚ_[l] K] [NeZero e] (P : PhiMod O K l e a ι)
omit [IsUltrametricDist K] [CompleteSpace K] [IsUnitBall O K] [Fintype ι] [DecidableEq ι]

theorem P2M_GlobalTheory_BK_FilAn_Ezpow_zero__06c5a2786260 : Ezpow K l e 0 = 1 := by sorry

alias «GlobalTheory».«BK».«FilAn».«Ezpow_zero'» := P2M_GlobalTheory_BK_FilAn_Ezpow_zero__06c5a2786260
