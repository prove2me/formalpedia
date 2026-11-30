-- Prove2me | Theorems.hex_c3.hex_6b.Thm_P2M_GlobalTheory_SymLiftMul_sym_val__e49454703f67
-- name    : P2M_GlobalTheory_SymLiftMul_sym_val__e49454703f67
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T13:34:29.181954+00:00
-- url     : https://prove2.me/theorems/c36ba400-bbfb-5854-96b3-169918381784
-- title:
--   P2 M Global Theory Sym Lift Mul sym val  e49454703f67: P2 M Global Theory Sym Lift Mul sym val  e49454703f67
-- statement:
--   The P2 M Global Theory Sym Lift Mul sym val  e49454703f67 construction uses the P2 M Global Theory Sym Lift Mul sym val  e49454703f67 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CuspFormEvaluations/UniversalSymLiftMulOdd.lean#L155-L170
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CuspFormEvaluations/UniversalSymLiftMulOdd.lean#L155-L170

import Mathlib
import Definitions.hex_18.hex_dd.Def_Formalism_LocalToGlobal_ProjectiveLattices_ThShort
import Definitions.hex_ba.hex_de.Def_Formalism_LocalToGlobal_ProjectiveLattices_ThGerm
import Definitions.hex_3c.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_SecBaseChangeAnySt
import Definitions.hex_58.hex_10.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_VtUniq
import Definitions.hex_22.hex_29.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_IsLocallyNoetherian
import Definitions.hex_a3.hex_56.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_ThetaGrpActsLinearly
import Definitions.hex_5a.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_WeilIsIffCommIsOfAndLiftSubsingleton
import Definitions.hex_75.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_UniversalSymLiftMulOdd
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
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.SymLiftMul
open GlobalTheory.CommPairing GlobalTheory.ThetaAct GlobalTheory.GlobalLift
variable {S : Scheme.{0}} {A : Over S} [GrpObj A] {L : LB A.left} {k : ℤ} {T T' : Over S}

theorem P2M_GlobalTheory_SymLiftMul_sym_val__e49454703f67 (hG : GlobalFnsSt) (hA : IsAbelianScheme A) (hL : L.IsLB) {θ : ThetaGrp A L k T} {n : ℕ} {x : T ⟶ A}
    (h : SymLift A L k n x θ) {ν : LB.Gen (negLB A L k T)} (hν : ν.IsGen) (σ : T' ⟶ T) {z : T'.left} {J}
    (hJ : Good L z J) (y : T' ⟶ A) :
    tval θ (lift σ ((σ ≫ x)⁻¹ * y)).left z J * nval ν (lift σ y).left z J *
      (tval θ (lift σ y⁻¹).left z J * (nval ν (lift σ ((σ ≫ x)⁻¹ * y)).left z J)⁻¹) = 1 := by sorry

alias «GlobalTheory».«SymLiftMul».«sym_val'» := P2M_GlobalTheory_SymLiftMul_sym_val__e49454703f67
