-- Prove2me | Theorems.hex_7e.hex_57.Thm_GlobalTheory_SymLiftMul_trans_trivial
-- name    : GlobalTheory.SymLiftMul.trans_trivial
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T11:28:08.365917+00:00
-- url     : https://prove2.me/theorems/7e571cc9-9336-5568-8c8a-f2289569de9e
-- title:
--   Sym Lift Mul: trans trivial
-- statement:
--   The Sym Lift Mul construction uses the trans trivial property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CuspFormEvaluations/UniversalSymLiftMulOdd.lean#L194-L252
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CuspFormEvaluations/UniversalSymLiftMulOdd.lean#L194-L252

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

theorem GlobalTheory.SymLiftMul.trans_trivial (hL : L.IsLB) {θ : ThetaGrp A L k T} {n : ℕ}
    (h : LB.Gen.Corr L _ _ _ _ (powGen A L k θ n) (LB.oneGen L)) (hn : θ.pt ^ n ≠ 1) (y : T ⊗ A ⟶ A)
    (z : (T ⊗ A).left) {i i' : L.ι}
    (hi : y.left z ∈ L.U i) (hi' : y.left z ∈ L.U i') :
    gm y.left z (L.U i ⊓ L.U i') (L.g i i') ^ k = 1 := by sorry
