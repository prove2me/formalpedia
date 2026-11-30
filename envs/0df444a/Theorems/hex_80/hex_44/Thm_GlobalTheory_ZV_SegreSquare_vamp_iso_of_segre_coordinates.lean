-- Prove2me | Theorems.hex_80.hex_44.Thm_GlobalTheory_ZV_SegreSquare_vamp_iso_of_segre_coordinates
-- name    : GlobalTheory.ZV.SegreSquare.vamp_iso_of_segre_coordinates
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T01:45:42.983952+00:00
-- url     : https://prove2.me/theorems/8044fde3-a327-5b17-9177-2708214b8cbe
-- title:
--   Segre Square: vamp iso of segre coordinates
-- statement:
--   The Segre Square construction uses the vamp iso of segre coordinates property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ModuliProofs/VampIsoOfSegreCoordinates.lean#L240-L248
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ModuliProofs/VampIsoOfSegreCoordinates.lean#L240-L248

import Mathlib
import Definitions.hex_b9.hex_40.Def_Development_AbelianVarietyTheory_Definitions_ModuliSpaces_SectionsHaveFiniteDimension
import Definitions.hex_f5.hex_19.Def_Development_AbelianVarietyTheory_Definitions_ModuliSpaces_FiniteHomogeneousInf
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_58.hex_d6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HeckeKer
import Definitions.hex_e0.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsHolPeriods
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_c5.hex_88.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_AmplePt
import Definitions.hex_61.hex_27.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ProjectiveRepresentationPullbackCoordinates
import Definitions.hex_69.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsSegreCoordinates
import Definitions.hex_27.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_VampIsoOfSegreCoordinates
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj TensorProduct
open GlobalTheory.ZM
open GlobalTheory.ZV
noncomputable section
open GlobalTheory GlobalTheory.ZV GlobalTheory.ZV.SegreSquare
open GlobalTheory.SegreCoord
variable {X Y : Scheme.{0}} {σ τ : Type}
variable {M : LB X} {th : σ → M.Sec} {p q : Y ⟶ X} {M₂ : LB Y} {th₂ : σ × σ → M₂.Sec}

theorem GlobalTheory.ZV.SegreSquare.vamp_iso_of_segre_coordinates : ∀ (K σ : Type) [Field K] [Finite σ] (Z : Over (Sp K)) (M : LB Z.left) (th : σ → M.Sec) (M₂ : LB (Z ⊗ Z).left) (th₂ : σ × σ → M₂.Sec), M.IsLB → M₂.IsLB → VAmp Z.hom M th → (∀ (T : Type) [CommRing T] (x : Sp T ⟶ (Z ⊗ Z).left) (v₁ v₂ : σ → T), SecCoord M th (x ≫ (fst Z Z).left) v₁ → SecCoord M th (x ≫ (snd Z Z).left) v₂ → SecCoord M₂ th₂ x (fun i => v₁ i.1 * v₂ i.2)) → VAmp (Z ⊗ Z).hom M₂ th₂ ∧ LBIso M₂ (LB.LinComb M (K := Fin 2) ![(fst Z Z).left, (snd Z Z).left] ![1, 1]) ∧ ∀ i i' : σ × σ, (∀ j, (th i.1).f j = (th i'.1).f j) → (∀ j, (th i.2).f j = (th i'.2).f j) → ∀ j, (th₂ i).f j = (th₂ i').f j := by sorry
