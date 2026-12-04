-- Prove2me | Theorems.hex_a5.hex_85.Thm_GlobalTheory_HkClopen_heckeKer_iff
-- name    : GlobalTheory.HkClopen.heckeKer_iff
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T16:49:14.497169+00:00
-- url     : https://prove2.me/theorems/a585db5a-44e1-5c6b-8e9f-98b782aad614
-- title:
--   Hk Clopen: hecke Ker iff
-- statement:
--   The Hk Clopen construction uses the hecke Ker iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ModuliProofs/ExistsClopenLocusTorsionSectionsHeckeKernel.lean#L164-L216
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ModuliProofs/ExistsClopenLocusTorsionSectionsHeckeKernel.lean#L164-L216

import Mathlib
import Definitions.hex_58.hex_d6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HeckeKer
import Definitions.hex_b4.hex_ee.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ThetaUnifAV
import Definitions.hex_78.hex_a1.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_GlobalSectionsRankAlgClosed
import Definitions.hex_bd.hex_b9.Def_Development_AbelianVarietyTheory_Definitions_ModuliSpaces_KerScheme
import Definitions.hex_55.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ObjIsAbelianSchemeDimRigidifiedSym
import Definitions.hex_42.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsClopenWeilIsIff
import Definitions.hex_9f.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsFiniteEtaleLevelCoverOfPowEqOne
import Definitions.hex_6b.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_AllUniformizationLawsHold
import Definitions.hex_b1.hex_69.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsClopenLocusTorsionSectionsHeckeKernel
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_e4.hex_fe.Thm_P2M_GlobalTheory_normal_domain_height_one__5612c3bf64ed
import Theorems.hex_46.hex_eb.Thm_P2M_UpperTheory_Reformulated_B_Qk17_isPrecomplete_finite_module__f12f74bf6019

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
open scoped CategoryTheory.Obj
open GlobalTheory.HkFam
noncomputable section
open GlobalTheory GlobalTheory.HkClopen
variable {S : Scheme.{0}}
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E}

theorem GlobalTheory.HkClopen.heckeKer_iff (D : Datum H) (t : SAB H S) (T : Over S) (𝔓 : Ideal (𝓞 E)) (p i n : ℕ) (g : Fin n → (T ⟶ t.G))
    (c : Ideal (𝓞 E) → ℕ) (hc : ∀ J, (p : 𝓞 E) ∈ J → Nat.card (t.tors T J) = c J) :
    (Function.Injective g ∧ ∃ C : Subgroup (T ⟶ t.G), (C : Set _) = Set.range g ∧ t.HeckeKer T D 𝔓 p i C) ↔
    (∀ j j', g j = g j' → j = j') ∧ (∃ j, g j = 1) ∧ (∀ j j', ∃ m, g m = g j * g j') ∧ (∀ j, ∃ m, g m = (g j)⁻¹) ∧
    (∀ j, ∀ a ∈ (Set.univ : Set (𝓞 E)), ∃ m, g m = g j ≫ t.act.act a) ∧
    (∀ J ∈ {J | J * 𝔓 = Ideal.span {(p : 𝓞 E)}}, Nat.card {j // ∀ a ∈ J, g j ≫ t.act.act a = 1} = c J) ∧
    (∀ j, ∀ a ∈ Ideal.span {(p : 𝓞 E)} * 𝔓.map (H.bar : 𝓞 E →+* 𝓞 E), g j ≫ t.act.act a = 1) ∧
    (∀ j j', Out.WeilIs t.G t.PP.L (p ^ 2 : ℕ) (g j) (g j') 1) ∧
    n = p ^ (2 * (Module.finrank ℚ E / 2 * (D.p + D.q))) ∧
    c (Ideal.span {(p : 𝓞 E)}) =
      Nat.card {j // ∀ a ∈ Ideal.span {(p : 𝓞 E)}, g j ≫ t.act.act a = 1} * Ideal.absNorm 𝔓 ^ i := by sorry
