-- Prove2me | Theorems.hex_c2.hex_8b.Thm_GlobalTheory_LevelEquivCompare_equivariance_typings_equiv
-- name    : GlobalTheory.LevelEquivCompare.equivariance_typings_equiv
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T12:16:35.396256+00:00
-- url     : https://prove2.me/theorems/c28b300c-d684-53eb-a933-4ee3dde4ffb7
-- title:
--   Level Equiv Compare: equivariance typings equiv
-- statement:
--   The Level Equiv Compare construction uses the equivariance typings equiv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EquivAtRecordOfEquivRow.lean#L416-L438
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EquivAtRecordOfEquivRow.lean#L416-L438

import Mathlib
import Definitions.hex_5b.hex_c9.Def_Formalism_LocalToGlobal_IndefiniteReal_OneMapT
import Definitions.hex_f1.hex_3d.Def_Formalism_LocalToGlobal_IndefiniteReal_FWTie
import Definitions.hex_34.hex_6c.Def_Formalism_LocalToGlobal_ProjectiveLattices_FnDefC
import Definitions.hex_1b.hex_f2.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_ColumnDataLaws
import Definitions.hex_37.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ActLevAndActBC
import Definitions.hex_d6.hex_41.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ExistsEmbExt
import Definitions.hex_37.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_WeightExponentsEmbeddingsDegree
import Definitions.hex_3a.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EquivAtRecordOfEquivRow
import Theorems.hex_e4.hex_cf.Thm_Formalism_BasicNotions_D7_NuFull_rank

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.LevelEquivCompare
open NumberField ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD
open Formalism Formalism.IndefR Formalism.IndefR.FWT Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR.Links
  Formalism.L2.Pj Formalism.IndefR.Datum
open GlobalTheory.FieldBC GlobalTheory.IndefiniteRowSideFullHecke.ColumnDataLaws
attribute [local instance] Formalism.BasicNotions.Host.cmStar

theorem GlobalTheory.LevelEquivCompare.equivariance_typings_equiv :
    (∀ (D : D7) (G : Type) [Group G] [Fintype G] (Pl0 T0 : Type) (A : FamIn D.what₂.LL G Pl0 T0 D.R.m) (T : CoreJ D)
      [Algebra T.Q.c.F D.what₂.LL] (R : RealDat D A T.Q.c.F) (F : Face D A) (i : Fin D.R.m),
      (∀ (Tp : Type) (tup : Tp → T0) (O : OMDat T.toCore R i Tp tup), Match O (rowOf O)) ∧
      (∀ Y : RowDat T G i, Match (omOf R Y) Y) ∧
      ∀ (Tp : Type) (tup : Tp → T0) (O : OMDat T.toCore R i Tp tup) (Y : RowDat T G i), Match O Y →
        (TiesFirst O F ↔ Y.Ties R F) ∧
        (Y.Ties R F →
          (∀ (cc : Y.U.Comp → ℂ) (κ : WeightFamilies.Wt D ((i : ℕ) + 1)), O.EquivAt κ cc ↔ ClauseBig Y R cc (wtA κ) κ.n) ∧
          (∀ cc : Y.U.Comp → ℂ,
            (∀ κ : WeightFamilies.Wt D ((i : ℕ) + 1), κ.n = (Vc D i).rank → O.EquivAt κ cc) ↔ Y.LevelEquiv R cc) ∧
          ((∃ cc : Y.U.Comp → ℂ, CUnit cc ∧ ∀ κ : WeightFamilies.Wt D ((i : ℕ) + 1), κ.n = (Vc D i).rank → O.EquivAt κ cc) ↔
            Y.EquivAt R) ∧
          ((∃ cc : Y.U.Comp → ℂ, CUnit cc ∧ Y.FrameConst R cc ∧
            ∀ κ : WeightFamilies.Wt D ((i : ℕ) + 1), κ.n = (Vc D i).rank → O.EquivAt κ cc) ↔ Y.EquivFrameAt R))) ∧
    (RowFirst ↔ RowSecond) ∧ (RowFirstFrame ↔ RowSecondFrame) ∧
    (EquivRowBare → RowFirst) ∧ (EquivRow → RowFirstFrame) := by sorry
