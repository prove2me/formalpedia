-- Prove2me | Theorems.hex_c5.hex_6c.Thm_GlobalTheory_RowsAtBase_exists_base_row_of_pins
-- name    : GlobalTheory.RowsAtBase.exists_base_row_of_pins
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T22:02:31.864439+00:00
-- url     : https://prove2.me/theorems/c56c62e4-e3b2-5364-bb1e-8c849a61243d
-- title:
--   Rows At Base: exists base row of pins
-- statement:
--   The Rows At Base construction uses the exists base row of pins property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsBaseLevelRowOfNonzeroGoodRowsPart.lean#L19-L29
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsBaseLevelRowOfNonzeroGoodRowsPart.lean#L19-L29

import Mathlib
import Definitions.hex_86.hex_f5.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_StableIffCarrierEq
import Definitions.hex_cb.hex_aa.Def_Formalism_LocalToGlobal_IndefiniteReal_LinksStage
import Definitions.hex_d5.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinRepApply
import Definitions.hex_1a.hex_84.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_GoodGeneric
import Definitions.hex_b1.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LevelRowsOrthogonalSumOfParts
import Definitions.hex_51.hex_82.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LevelTypeEigenfunctionOfLiftableElement
import Definitions.hex_7d.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LevelGroupActionOnAdelicFunctionsEqZeroOfNoLift
import Definitions.hex_e0.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsLevelVectorGoodTypeStableSubspace
import Definitions.hex_5b.hex_77.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsBaseLevelRowOfNonzeroGoodRowsPart
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum Formalism.IndefR.Cx
open scoped TensorProduct InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open Formalism.IndefR.RecTie Formalism.IndefR.Lev Formalism.L2.Rows GlobalTheory.Mem GlobalTheory.Mem.R3
noncomputable section
open GlobalTheory GlobalTheory.RowsAtBase

theorem GlobalTheory.RowsAtBase.exists_base_row_of_pins : ∀ (D : D7) (G : Type) [Group G] [Fintype G] (Pl0 I0 T : Type) (A3 : FamIn3 D.what₂.LL G Pl0 I0 (List ℕ) T D.R.m) (Ks : Type) [Field Ks] [NumberField Ks] [Algebra Ks D.what₂.LL] (R : RealDat3 D A3 Ks) (F : Face3 D A3) (cG : G0 R.Pg D.R.r ≃* G0g D.nd), Inputs D → Pins R F cG → Holds R F → GlobalTheory.CuspMult.MultEq R.toRealDat → (∀ χ ∈ A3.A.X, chiIdem χ * lvlIdem F.P0 F.ψ0 ≠ 0) → ∀ p, R.EEp3 p ≠ ⊥ → (R.toCx3 F).EEp p ⊓ (R.toCx3 F).EEl false ≠ ⊥ := by sorry
