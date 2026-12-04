-- Prove2me | Theorems.hex_9a.hex_be.Thm_GlobalTheory_ConstRatio_IsStage_exists_half
-- name    : GlobalTheory.ConstRatio.IsStage.exists_half
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T12:14:25.380484+00:00
-- url     : https://prove2.me/theorems/9abe0483-c8d2-5eba-a831-85d6b7a8ff1f
-- title:
--   Is Stage: exists half
-- statement:
--   The Is Stage construction uses the exists half property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/RatInOfUnit.lean#L149-L162
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/RatInOfUnit.lean#L149-L162

import Mathlib
import Definitions.hex_59.hex_02.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_UnitCharTriangle
import Definitions.hex_62.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_RatInOfUnit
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
open scoped Pointwise TensorProduct InnerProductSpace ComplexOrder
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.ConstRatio
open GlobalTheory.Grid GlobalTheory.IndefiniteRowSideFullHecke.UnitCharTriangle
variable {D : D7}
variable {G₀ : Type} [Group G₀] [Fintype G₀] {Pl0 T : Type} {Fam : FamIn D.what₂.LL G₀ Pl0 T D.R.m}
  {Ks : Type} [Field Ks] [NumberField Ks] [Algebra Ks D.what₂.LL] {R : RealDat D Fam Ks}

theorem GlobalTheory.ConstRatio.IsStage.exists_half {G : GridPre R} {i j : Fin D.R.m} {p q : ℕ} {A A' WW : HSp D} {X : Tri T A A' WW}
    (h : IsStage G i j p q X) : ∃ e : ℕ, A.rank = A'.rank + 2 * e ∧ 2 ≤ e ∧ e ≤ bigN D := by sorry
