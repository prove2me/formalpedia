-- Prove2me | Theorems.hex_d0.hex_95.Thm_GlobalTheory_isAmpleLB_basic
-- name    : GlobalTheory.isAmpleLB_basic
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T08:58:21.634528+00:00
-- url     : https://prove2.me/theorems/d095d18f-b23b-493c-bf40-1e7a268ef80b
-- title:
--   Global Theory: is Ample LB basic
-- statement:
--   The Global Theory construction uses the is Ample LB basic property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CovolumeBounds/IsProjOverIffIsProperAndExistsIsAmpleLB.lean#L453-L482
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CovolumeBounds/IsProjOverIffIsProperAndExistsIsAmpleLB.lean#L453-L482

import Mathlib
import Definitions.hex_d2.hex_db.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_IsAmpleLBOfRelAmpleOfIsAffine
import Definitions.hex_e8.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_IsProjOverMorphismRestrictOfRelAmple
import Definitions.hex_91.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_RelAmpleExternalTensorPowerGroupPower
import Definitions.hex_71.hex_4d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_AbProj
import Definitions.hex_c2.hex_73.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_BCTools
import Definitions.hex_ef.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_IsProjOverIffIsProperAndExistsIsAmpleLB
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.QCoh.Qcqs GlobalTheory.Cartier GlobalTheory.AbLaw GlobalTheory.ProjSpace GlobalTheory.LBGerm
variable {X Y Z S : Scheme.{0}}
attribute [local instance] Over.cartesianMonoidalCategory

theorem GlobalTheory.isAmpleLB_basic :
    (∀ {X : Scheme.{0}} {L M : LB X}, L.IsLB → M.IsLB → LBIso L M → (IsAmpleLB L ↔ IsAmpleLB M)) ∧
    (∀ {X : Scheme.{0}} {L : LB X} {n : ℕ}, L.IsLB → 1 ≤ n → (IsAmpleLB (lbPow L n) ↔ IsAmpleLB L)) ∧
    (∀ {X Y : Scheme.{0}} {L : LB X} (f : Y ⟶ X), IsAffineHom f → IsAmpleLB L → IsAmpleLB (L.pull f)) ∧
    (∀ {X Y S S' : Scheme.{0}} {L : LB X} {π : Y ⟶ X} {f' : Y ⟶ S'} {f : X ⟶ S} {g : S' ⟶ S},
      IsPullback π f' f g → IsAffineHom g → IsAmpleLB L → IsAmpleLB (L.pull π)) ∧
    (∀ {X Y : Scheme.{0}} {L : LB X} (f : Y ⟶ X), IsImmersion f → QuasiCompact f → IsAmpleLB L →
      IsAmpleLB (L.pull f)) ∧
    (∀ {X : Scheme.{0}} {L M N : LB X}, IsAmpleLB L → IsGenerated M → N.IsLB →
      (∃ t : (LB.div (LB.div N L) M).Gen, t.IsGen) → IsAmpleLB N) ∧
    (∀ (R : Type) [CommRing R] (N : ℕ), IsAmpleLB (O1 R N)) ∧
    (∀ {R : Type} [CommRing R] {X : Scheme.{0}} {L : LB X} (f : X ⟶ Sp R), LocallyOfFiniteType f → IsAmpleLB L →
      (∃ n, 1 ≤ n ∧ ∃ (M : ℕ) (t : Fin (M + 1) → (lbPow L n).Sec) (ht : ⨆ i, nonzeroLocus (t i) = ⊤),
        IsImmersion (toProj f t ht)) ∧ IsQProjOver f) ∧
    (∀ {R : Type} [CommRing R] {X : Scheme.{0}} {L : LB X} (f : X ⟶ Sp R), IsProper f → IsAmpleLB L →
      (∃ n, 1 ≤ n ∧ ∃ (M : ℕ) (t : Fin (M + 1) → (lbPow L n).Sec), VeryAmpleBy f (lbPow L n) t) ∧ IsProjOver f) ∧
    (∀ {S : Scheme.{0}} (A : Over S) [GrpObj A] {L : LB A.left}, IsAbelianScheme A → L.IsLB →
      (∀ U : S.Opens, IsAffineOpen U → IsAmpleLB (L.pull (A.hom ⁻¹ᵁ U).ι)) → RelAmple A L) ∧
    (∀ {R : Type} [CommRing R] {X Y : Scheme.{0}} (g : Y ⟶ X) (f : X ⟶ Sp R), IsFinite g → IsProjOver f →
      IsProjOver (g ≫ f)) ∧
    (∀ {X Y Z S : Scheme.{0}} {L : LB X} {M : LB Y} {N : LB Z} {p : Z ⟶ X} {q : Z ⟶ Y} {f : X ⟶ S} {g : Y ⟶ S},
      IsPullback p q f g → S.IsSeparated → IsAmpleLB L → IsAmpleLB M → N.IsLB →
      (∃ t : (LB.div (LB.div N (L.pull p)) (M.pull q)).Gen, t.IsGen) → IsAmpleLB N) ∧
    (∀ {S : Scheme.{0}} {G' G : Over S} {j : ℕ} {pr : Fin j → (G' ⟶ G)} {L : LB G.left}, IsAffine S →
      IsLimit (Fan.mk G' pr) → IsAmpleLB L → IsAmpleLB (boxLB L pr)) := by sorry
