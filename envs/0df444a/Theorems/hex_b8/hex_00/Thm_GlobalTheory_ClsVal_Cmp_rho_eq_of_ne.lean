-- Prove2me | Theorems.hex_b8.hex_00.Thm_GlobalTheory_ClsVal_Cmp_rho_eq_of_ne
-- name    : GlobalTheory.ClsVal.Cmp.rho_eq_of_ne
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-02T11:58:19.958573+00:00
-- url     : https://prove2.me/theorems/b800ea3b-6dfa-5de9-acaa-1c97633963e5
-- title:
--   Cmp: rho eq of ne
-- statement:
--   The Cmp construction uses the rho eq of ne property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SiegelThetaTransformation/ValuesAlgIffValuesUnitOfNe.lean#L47-L99
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SiegelThetaTransformation/ValuesAlgIffValuesUnitOfNe.lean#L47-L99

import Mathlib
import Definitions.hex_b5.hex_ab.Def_Development_AbelianVarietyTheory_BlockTheory_ClassSums_ReadingWithSpecialisation
import Definitions.hex_f0.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_ProdLevelOneThetaEqVacuumTheta
import Definitions.hex_a5.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_LevelStructureProperties
import Definitions.hex_ba.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_FgOfSmulLe
import Definitions.hex_bb.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_HomLieEquivScalarTmul
import Definitions.hex_6b.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsPushEquiv
import Definitions.hex_a3.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ObjPull
import Definitions.hex_22.hex_29.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_IsLocallyNoetherian
import Definitions.hex_7e.hex_13.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_HolomorphicFamilies_CmHostUnitAddConjEqOne
import Definitions.hex_79.hex_42.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_ValuesAlgIffValuesUnitOfNe
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory NumberField Matrix Complex
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.FD GlobalTheory GlobalTheory.ThFr
open ReciprocityTheory.ChartRestriction.G.Geo.Tor hiding Level
open GlobalTheory.SW hiding Level
open Formalism.L2.Pj GlobalTheory.Dict GlobalTheory.ClsVal GlobalTheory.IndefiniteRowSideFullHecke.ReadingWithSpecialisation
open scoped Classical
open GlobalTheory GlobalTheory.ClsVal GlobalTheory.ClsVal.Cmp
noncomputable section
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r g q0 n : ℕ} {H : Host E} {Dw : Datum H}
  {l : Geo.Tor.Level H} {Xo : Moduli Dw l} {c : Coeff l}

theorem GlobalTheory.ClsVal.Cmp.rho_eq_of_ne (hpq : Dw.p ≠ Dw.q) {l₂ : Geo.Tor.Level H} {Xo₂ : Moduli Dw l₂} {π : Xo₂.X ⟶ Xo.X}
    (m : SABMap Xo₂.univ.t Xo.univ.t π) {k : Type} [Field k] [IsAlgClosed k] {x : Sp k ⟶ Xo₂.X}
    {β : KA l →+* k} {β₂ : KA l₂ →+* k} (h : (x ≫ π) ≫ Xo.s = spMap β) (h₂ : x ≫ Xo₂.s = spMap β₂) :
    β (baseKA l).ρ = β₂ (baseKA l₂).ρ := by sorry
