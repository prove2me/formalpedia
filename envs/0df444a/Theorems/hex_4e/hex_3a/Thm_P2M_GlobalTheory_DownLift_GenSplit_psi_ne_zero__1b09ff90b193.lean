-- Prove2me | Theorems.hex_4e.hex_3a.Thm_P2M_GlobalTheory_DownLift_GenSplit_psi_ne_zero__1b09ff90b193
-- name    : P2M_GlobalTheory_DownLift_GenSplit_psi_ne_zero__1b09ff90b193
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T21:00:04.60414+00:00
-- url     : https://prove2.me/theorems/4e3a1790-b57f-5d96-a172-6d7415ed5bbb
-- title:
--   P2 M Global Theory Down Lift Gen Split psi ne zero  1b09ff90b193: P2 M Global Theory Down Lift Gen Split psi ne zero  1b09ff90b193
-- statement:
--   The P2 M Global Theory Down Lift Gen Split psi ne zero  1b09ff90b193 construction uses the P2 M Global Theory Down Lift Gen Split psi ne zero  1b09ff90b193 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/HeisenbergRelationsExtendToPlaceCommonEigen.lean#L21-L25
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/HeisenbergRelationsExtendToPlaceCommonEigen.lean#L21-L25

import Mathlib
import Definitions.hex_2a.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_RankWeightComponentEq
import Definitions.hex_3e.hex_90.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_JointEigenvectorsEqZeroOfSumEqZero
import Definitions.hex_7e.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_HeisenbergRelationsExtendToPlaceCommonEigen
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix
open Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef
open Formalism.IndefR.Lev Formalism.IndefR.Mult Formalism.IndefR.Datum Formalism.IndefR.Cx Formalism.IndefR.Links
open scoped TensorProduct InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.DownLift
open GlobalTheory.DownLift.GenFinite
open GlobalTheory.IndefiniteRowSideFullHecke.RestrictedTensorSplitting (FinPl idem SplitProj IsIdemOf IsProjAt adjCo grpCo frCo)
open GlobalTheory.DownLift.GenSplit
noncomputable section
open GlobalTheory GlobalTheory.DownLift GlobalTheory.DownLift.GenSplit
variable {D : D7}

theorem P2M_GlobalTheory_DownLift_GenSplit_psi_ne_zero__1b09ff90b193 (ψ : AddChar (AF D.host.F) ℂ) (a : AF D.host.F) : ψ a ≠ 0 := by sorry

alias «GlobalTheory».«DownLift».«GenSplit».«psi_ne_zero'» := P2M_GlobalTheory_DownLift_GenSplit_psi_ne_zero__1b09ff90b193
