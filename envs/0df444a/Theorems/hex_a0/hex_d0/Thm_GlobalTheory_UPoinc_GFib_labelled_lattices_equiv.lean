-- Prove2me | Theorems.hex_a0.hex_d0.Thm_GlobalTheory_UPoinc_GFib_labelled_lattices_equiv
-- name    : GlobalTheory.UPoinc.GFib.labelled_lattices_equiv
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T15:05:36.790289+00:00
-- url     : https://prove2.me/theorems/a0d0c77a-bcaa-58c9-9530-a76fd67abd45
-- title:
--   GFib: labelled lattices equiv
-- statement:
--   The GFib construction uses the labelled lattices equiv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LabelledUnitaryTraitsLatticesEquivConnectedFibre.lean#L46-L103
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LabelledUnitaryTraitsLatticesEquivConnectedFibre.lean#L46-L103

import Mathlib
import Definitions.hex_6f.hex_a2.Def_Development_AbelianVarietyTheory_Definitions_Divisors_NonemptyUWit
import Definitions.hex_9c.hex_d5.Def_Development_AbelianVarietyTheory_Statements_SemistableTorsion_ImmersedBy
import Definitions.hex_34.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LabRange
import Definitions.hex_b2.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsTorPartTorusExtension
import Definitions.hex_d5.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsTorsExt
import Definitions.hex_6a.hex_00.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorusRankEqRankThetaGroupOfPointPerpStatement
import Definitions.hex_aa.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaGroupOfPointEqAlongModelHomStatement
import Definitions.hex_76.hex_91.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitaryTraitLabelsSurjectiveKernelStatement
import Definitions.hex_46.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitaryEndomorphismsTorsionExtendSemiAbelianStatement
import Definitions.hex_6f.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CharacterLatticeUnitaryClassicalTraitCentreStatement
import Definitions.hex_3a.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CharacterLatticeAtFibreConstPreconnectedStatement
import Definitions.hex_ee.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CharacterLatticeAtFibreUniqueUpToIsoStatement
import Definitions.hex_09.hex_52.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_NormNatCastPadicAlgClOfCoprime
import Definitions.hex_eb.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LabelledUnitaryTraitsLatticesEquivConnectedFibre
import Theorems.hex_03.hex_1a.Thm_Formalism_BaseCaseIdentities_OrdGE_X
import Theorems.hex_a7.hex_5b.Thm_GlobalTheory_ArcPull_IsFibreIso_base
import Theorems.hex_8d.hex_46.Thm_GlobalTheory_FormalLog_CZ_pt
import Theorems.hex_ec.hex_67.Thm_GlobalTheory_IsSiegel_mk
import Theorems.hex_1a.hex_f9.Thm_GlobalTheory_ZJ_TestNorm_IsLift_base

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory IsLocalRing NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.AnForm.R
open GlobalTheory.Toroidal GlobalTheory.Models GlobalTheory.LN GlobalTheory.ShFam GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.ZH GlobalTheory.Poinc
open scoped CategoryTheory.Obj
open GlobalTheory.UPoinc
attribute [local instance] Over.cartesianMonoidalCategory
open Classical
open GlobalTheory.Poinc.FibLat

theorem GlobalTheory.UPoinc.GFib.labelled_lattices_equiv : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Host E) (Dw : Datum H), 1 ≤ Dw.p + Dw.q → ∀ (l : Geo.Tor.Level H) (Xo : Moduli Dw l) (cf : Coeff l) (C : UCompact Xo cf), ∀ (X : USetup C) (wi : UWit X) (Y : RatModel X.o₁ X.Ω₁) (U₀ : Y.Z.Opens) (EE : Y.Lat X.S.J) (_ : ZHOut X.ρ Y U₀ EE) (q : Y.Z ⟶ X.M.Z), X.S.Over₀ Y U₀ → X.S.IsEE Y U₀ EE → IsProper q → Y.pt ≫ q = X.M.pt → ∀ (p : ℕ) [Fact p.Prime] (z : X.M.Z), _root_.IsPreconnected (q.base ⁻¹' {z}) → ∀ (ct ct' : UCTrait X p z) (y y' : Sp (OO p) ⟶ Y.Z), y ≫ q = ct.y → y' ≫ q = ct'.y → ∀ (yy : X.S.Gam →+ ModN (X.S.r * X.S.N) ct.T.P.D.toPre.X) (yy' : X.S.Gam →+ ModN (X.S.r * X.S.N) ct'.T.P.D.toPre.X), UIsLabW X wi ct yy → UIsLabW X wi ct' yy' → ∃ θ : ct.T.P.D.toPre.X ≃+ ct'.T.P.D.toPre.X, (∀ a μ, yy a = QuotientAddGroup.mk μ → yy' a = QuotientAddGroup.mk (θ μ)) ∧ ∀ (a : 𝓞 E) v, θ (a • v) = a • θ v := by sorry
