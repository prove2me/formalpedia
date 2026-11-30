-- Prove2me | Theorems.hex_c5.hex_89.Thm_GlobalTheory_FrameFinite_exists_gen_of_affine
-- name    : GlobalTheory.FrameFinite.exists_gen_of_affine
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T23:43:20.662163+00:00
-- url     : https://prove2.me/theorems/c589bb06-6a19-4f74-bcd5-2f333d786c86
-- title:
--   Frame Finite: exists gen of affine
-- statement:
--   The Frame Finite construction uses the exists gen of affine property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ModuliProofs/IsFiniteOfAmpleDeterminantFramesPullback.lean#L41-L84
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ModuliProofs/IsFiniteOfAmpleDeterminantFramesPullback.lean#L41-L84

import Mathlib
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_58.hex_d6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HeckeKer
import Definitions.hex_66.hex_5a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_RigidSys
import Definitions.hex_6a.hex_f4.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_Splits
import Definitions.hex_42.hex_3e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_GtBaseChangeSt
import Definitions.hex_b4.hex_ee.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ThetaUnifAV
import Definitions.hex_d6.hex_b9.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_AdmissiblePadicIntMaximalIdeal
import Definitions.hex_d7.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsStableBasOfPullback
import Definitions.hex_ab.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_LocallyQuasiFiniteOfTrivialOnFibres
import Definitions.hex_9e.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_IsFiniteOfAmpleDeterminantFramesPullback
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Out
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
noncomputable section
open GlobalTheory GlobalTheory.FrameFinite
open GlobalTheory.SecAff GlobalTheory.LN GlobalTheory.ThetaAct GlobalTheory.GeomPointSections GlobalTheory.FrameBasis

theorem GlobalTheory.FrameFinite.exists_gen_of_affine {X Z : Scheme.{0}} {A : LB Z} (hA : A.IsLB) (q : X ⟶ Z)
    (R : ∀ (T : Scheme.{0}) (_ : T ⟶ X) (_ : A.ι), Γ(T, ⊤) → Prop)
    (ex : ∀ (T : Scheme.{0}) [IsAffine T] (r : T ⟶ X) (i : A.ι), (∀ t, q (r t) ∈ A.U i) → ∃ d, IsUnit d ∧ R T r i d)
    (re : ∀ (T T' : Scheme.{0}) (s : T' ⟶ T) (r : T ⟶ X) i d, R T r i d → R T' (s ≫ r) i (pa s (le_pre_top _) d))
    (cmp : ∀ (T : Scheme.{0}) [IsAffine T] (r : T ⟶ X) i j d d' (h : ⊤ ≤ (r ≫ q) ⁻¹ᵁ (A.U i ⊓ A.U j)),
      R T r i d → R T r j d' → d = pa (r ≫ q) h (A.g i j).val * d') :
    ∃ t : (A.pull q).Gen, t.IsGen := by sorry
