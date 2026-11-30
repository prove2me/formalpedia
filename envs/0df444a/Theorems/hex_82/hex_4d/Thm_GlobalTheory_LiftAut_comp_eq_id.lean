-- Prove2me | Theorems.hex_82.hex_4d.Thm_GlobalTheory_LiftAut_comp_eq_id
-- name    : GlobalTheory.LiftAut.comp_eq_id
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T04:07:44.420372+00:00
-- url     : https://prove2.me/theorems/824d2d26-6dc6-5318-9ae0-8a8e6ccd7c14
-- title:
--   Lift Aut: comp eq id
-- statement:
--   The Lift Aut construction uses the comp eq id property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ModuliProofs/LiftOfUniqueOfSimilitude.lean#L142-L161
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ModuliProofs/LiftOfUniqueOfSimilitude.lean#L142-L161

import Mathlib
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_58.hex_d6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HeckeKer
import Definitions.hex_66.hex_5a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_RigidSys
import Definitions.hex_6a.hex_f4.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_Splits
import Definitions.hex_42.hex_3e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_GtBaseChangeSt
import Definitions.hex_92.hex_3e.Def_Development_AbelianVarietyTheory_Definitions_ModuliSpaces_AuxiliaryInertOddPrime
import Definitions.hex_c4.hex_6b.Def_Development_AbelianVarietyTheory_Statements_HeckeInFamilies_GenericMemChart
import Definitions.hex_e5.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsSabCancel
import Definitions.hex_91.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsFormEqOne
import Definitions.hex_ab.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsObjTwistBySimilitude
import Definitions.hex_36.hex_49.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_IsReducedIsNormalSchemeIsLocallyNoetherianOfSmoo
import Definitions.hex_a0.hex_da.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_LiftOfUniqueOfSimilitude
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
open scoped CategoryTheory.Obj TensorProduct Pointwise
open GlobalTheory.Models
noncomputable section
open GlobalTheory GlobalTheory.LiftAut
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {D : Datum H}

theorem GlobalTheory.LiftAut.comp_eq_id {l : Level H} (Xo : Moduli D l) (ω ω' : Sim D)
    (hM : ∀ a, D.ModN l.M (ω.f l.M (ω'.f l.M a) - a)) (hA : ∀ a, D.ModN l.A (ω.f l.A (ω'.f l.A a) - a))
    (f f' : Xo.X ⟶ Xo.X) (m : SABMap Xo.univ.t Xo.univ.t f) (m' : SABMap Xo.univ.t Xo.univ.t f')
    (hf : f ≫ Xo.s = Xo.s) (hf' : f' ≫ Xo.s = Xo.s)
    (h : ∀ a, (Xo.univ.eta (ω.f l.M a)).left ≫ m.φ = f ≫ (Xo.univ.eta a).left)
    (h' : ∀ a, (Xo.univ.eta (ω'.f l.M a)).left ≫ m'.φ = f' ≫ (Xo.univ.eta a).left)
    (k : ∀ a, (Xo.univ.etaA (ω.f l.A a)).left ≫ m.φ = f ≫ (Xo.univ.etaA a).left)
    (k' : ∀ a, (Xo.univ.etaA (ω'.f l.A a)).left ≫ m'.φ = f' ≫ (Xo.univ.etaA a).left) : f ≫ f' = 𝟙 _ := by sorry
