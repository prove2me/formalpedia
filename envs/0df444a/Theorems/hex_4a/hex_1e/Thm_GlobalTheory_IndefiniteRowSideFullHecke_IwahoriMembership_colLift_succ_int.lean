-- Prove2me | Theorems.hex_4a.hex_1e.Thm_GlobalTheory_IndefiniteRowSideFullHecke_IwahoriMembership_colLift_succ_int
-- name    : GlobalTheory.IndefiniteRowSideFullHecke.IwahoriMembership.colLift_succ_int
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T12:18:51.001887+00:00
-- url     : https://prove2.me/theorems/4a1e4c39-48c1-500d-b139-5f24ea833e8b
-- title:
--   Iwahori Membership: col Lift succ int
-- statement:
--   The Iwahori Membership construction uses the col Lift succ int property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/TwistedDiscreteSeries/OppositeColumnLifts.lean#L270-L276
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/TwistedDiscreteSeries/OppositeColumnLifts.lean#L270-L276

import Mathlib
import Definitions.hex_a6.hex_de.Def_Formalism_LocalToGlobal_IndefiniteReal_LinksChar
import Definitions.hex_11.hex_52.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_NodeYPredEqChainVertexAtRowZeroLast
import Definitions.hex_84.hex_02.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_OppositeColumnLifts
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix
open Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.DivisionValues
open Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum
open GlobalTheory.Grid
open scoped Pointwise TensorProduct InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.IndefiniteRowSideFullHecke GlobalTheory.IndefiniteRowSideFullHecke.IwahoriMembership
variable {D : D7}
variable {G₀ : Type} [Group G₀] [Fintype G₀] {Pl0 T : Type} {A : FamIn D.what₂.LL G₀ Pl0 T D.R.m}
  {Ks : Type} [Field Ks] [NumberField Ks] [Algebra Ks D.what₂.LL] {R : RealDat D A Ks} {G : GridDat R}

theorem GlobalTheory.IndefiniteRowSideFullHecke.IwahoriMembership.colLift_succ_int (h : G.IsLifts) (t : T) {j n : ℕ} (hj : j ≤ D.R.m) (hn : n < D.R.m) (f : ∀ i, DX G i j)
    (hf : IsFinVec R.ψ R.θ true (G.V (n + 1) j) (G.V n j) (f n)) (P : ∀ i, Pol (G.V (i + 1) j) (G.V i j)) (F : G.CV 0 j)
    (v : SmT (G.V 0 j).M) :
    (G.colLift t j f (n + 1) F).1 (colVec G j P (n + 1) v) =
      (G.X n j).int (G.meas t n j) (fock R.ψ R.θ true (G.V (n + 1) j) (G.V n j) (f n) (P n))
        ((G.colLift t j f n F).1 (colVec G j P n v)) := by sorry
