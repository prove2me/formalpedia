-- Prove2me | Theorems.hex_79.hex_db.Thm_GlobalTheory_DownLift_GenSplit_offPl_sub_idem
-- name    : GlobalTheory.DownLift.GenSplit.offPl_sub_idem
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T21:00:11.738853+00:00
-- url     : https://prove2.me/theorems/79dbb572-214e-50a8-8d25-ae1bdc5ef919
-- title:
--   Gen Split: off Pl sub idem
-- statement:
--   The Gen Split construction uses the off Pl sub idem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/HeisenbergRelationsExtendToPlaceCommonEigen.lean#L109-L124
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/HeisenbergRelationsExtendToPlaceCommonEigen.lean#L109-L124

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

theorem GlobalTheory.DownLift.GenSplit.offPl_sub_idem {S T : HSp D} {Sb : Finset (FinPl D)} {v : FinPl D} {u : WO S T}
    (hu : OffPl (dropPl Sb v) u) : OffPl Sb (u - idem D (.inl v) • u) := by sorry
