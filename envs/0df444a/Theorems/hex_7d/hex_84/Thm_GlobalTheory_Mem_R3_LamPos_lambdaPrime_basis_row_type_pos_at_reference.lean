-- Prove2me | Theorems.hex_7d.hex_84.Thm_GlobalTheory_Mem_R3_LamPos_lambdaPrime_basis_row_type_pos_at_reference
-- name    : GlobalTheory.Mem.R3.LamPos.lambdaPrime_basis_row_type_pos_at_reference
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T04:40:11.29225+00:00
-- url     : https://prove2.me/theorems/7d84d1e6-4854-5d77-8e42-096a33818000
-- title:
--   Lam Pos: lambda Prime basis row type pos at reference
-- statement:
--   The Lam Pos construction uses the lambda Prime basis row type pos at reference property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/LambdaPrimeBasisRowTypePosAtReference.lean#L12-L21
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/LambdaPrimeBasisRowTypePosAtReference.lean#L12-L21

import Mathlib
import Definitions.hex_86.hex_f5.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_StableIffCarrierEq
import Definitions.hex_59.hex_00.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LambdaPrimeBasisRowTypePosAtReference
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
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.R3 GlobalTheory.Mem.R3.LamPos

theorem GlobalTheory.Mem.R3.LamPos.lambdaPrime_basis_row_type_pos_at_reference : ∀ (D : D7) (G : Type) [Group G] [Fintype G] (Pl0 I0 T : Type) (A3 : FamIn3 D.what₂.LL G Pl0 I0 (List ℕ) T D.R.m) (Ks : Type) [Field Ks] [NumberField Ks] [Algebra Ks D.what₂.LL] (R : RealDat3 D A3 Ks) (F : Face3 D A3) (cG : G0 R.Pg D.R.r ≃* G0g D.nd) (X0 : BaseLevelRowSide D) (Y : Read (A3 := A3) R.toRealDat F.lv2 X0) (Z : ReadL R F X0 Y), Pins R F cG → Holds R F → Lam3 Z → (∀ σ (i : Fin D.R.m), D.what₂.isot ((i : ℕ) + 1) (D.what₂.ft σ) ≠ ⊥) → ∀ σ, ∀ j ∈ Finset.Icc 1 D.R.m, 0 < D.what₂.lamP D.what₂.mu0 j (D.what₂.ft σ) := by sorry
