-- Prove2me | Theorems.hex_83.hex_02.Thm_GlobalTheory_PELPeriod_exists_act
-- name    : GlobalTheory.PELPeriod.exists_act
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T08:11:52.571699+00:00
-- url     : https://prove2.me/theorems/83027160-95ab-50b9-b105-e8b39262799e
-- title:
--   PELPeriod: exists act
-- statement:
--   The PELPeriod construction uses the exists act property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ModuliProofs/AdjointBaseChange.lean#L71-L117
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ModuliProofs/AdjointBaseChange.lean#L71-L117

import Mathlib
import Definitions.hex_f5.hex_19.Def_Development_AbelianVarietyTheory_Definitions_ModuliSpaces_FiniteHomogeneousInf
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_58.hex_d6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HeckeKer
import Definitions.hex_e0.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsHolPeriods
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_39.hex_8c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ThetaCore
import Definitions.hex_e7.hex_35.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_SabPull
import Definitions.hex_ed.hex_22.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_LbIsoLinComb
import Definitions.hex_12.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_WeilIsGrpPullbackOfCommute
import Definitions.hex_6b.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsPushEquiv
import Definitions.hex_bb.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsFibreAct
import Definitions.hex_ab.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_AdjointBaseChange
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj TensorProduct
open GlobalTheory.ZM
open GlobalTheory GlobalTheory.PELPeriod

theorem GlobalTheory.PELPeriod.exists_act {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {D : Datum H} {o : Type}
    [CommRing o] {g k : ℕ} {J : Type} {b : TBase o k} {em : o →+* ℂ} {a : J → 𝓞 E}
    {bas : (Fin (2 * g) → ℤ) ≃ₗ[ℤ] D.La} {ρ : o} {t : TObj g k J b (spMap em)} (h : PELClass D a bas ρ em t) :
    ∃ act : OAct (𝓞 E) t.pol.A, (∀ j, act.act (a j) = t.act j) ∧ DetCond D act (𝟙 (Sp ℂ)) (em ρ) ∧
      (∀ c, LBIso (cubeLB t.pol.A ![fst t.pol.A t.pol.A ≫ act.act c, snd t.pol.A t.pol.A] t.pol.L)
        (cubeLB t.pol.A ![fst t.pol.A t.pol.A, snd t.pol.A t.pol.A ≫ act.act (H.bar c)] t.pol.L)) ∧
      ∃ I : TateIso D ℂ (Over.mk (𝟙 (Sp ℂ)) ⟶ t.pol.A) (fun c y => y ≫ act.act c)
          (fun n y y' c => Out.WeilIs t.pol.A t.pol.L n y y' (unitOn c)),
        (I.ζ k : ℂ) = em b.ζ ∧ ∀ i, (I.ev k (bas (Pi.single i 1))).left = (t.pt i).left := by sorry
