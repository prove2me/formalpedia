-- Prove2me | Theorems.hex_ab.hex_fc.Thm_GlobalTheory_FlatRow_EigLocal_eigBasis_of_loc
-- name    : GlobalTheory.FlatRow.EigLocal.eigBasis_of_loc
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T15:35:29.161956+00:00
-- url     : https://prove2.me/theorems/abfc2c1a-7286-574f-bc06-39b4e2d2751d
-- title:
--   Eig Local: eig Basis of loc
-- statement:
--   The Eig Local construction uses the eig Basis of loc property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/IsLieEigenbasisOfLocalizationsAtPrime.lean#L126-L161
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/IsLieEigenbasisOfLocalizationsAtPrime.lean#L126-L161

import Mathlib
import Definitions.hex_9c.hex_af.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_FibreIff
import Definitions.hex_bb.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_HomLieEquivScalarTmul
import Definitions.hex_96.hex_94.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_BCRing
import Definitions.hex_03.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsLieEigenbasisOfLocalizationsAtPrime
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_be.hex_82.Thm_GlobalTheory_AmpleLocal_Gen_loc
import Theorems.hex_a2.hex_2e.Thm_GlobalTheory_KuennethOne_loc
import Theorems.hex_fc.hex_0c.Thm_GlobalTheory_ZM_NearBuild_Den_loc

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
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
open GlobalTheory GlobalTheory.IndefiniteRowSideFullHecke GlobalTheory.CM GlobalTheory.FlatDegreeCompare Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Pj GlobalTheory.FlatRow
open GlobalTheory GlobalTheory.FlatRow GlobalTheory.FlatRow.EigLocal
open GlobalTheory.Serre

theorem GlobalTheory.FlatRow.EigLocal.eigBasis_of_loc {R O M : Type} [CommRing R] [AddCommGroup M] [Module R M] [SMul O M] (χ : O → R) {m : ℕ}
    (u : Fin m → M)
    (loc : ∀ (p : Ideal R) [p.IsPrime], ∃ (M' : Type) (_ : AddCommGroup M') (_ : Module (Localization.AtPrime p) M')
      (_ : SMul O M') (ρ : M →ₛₗ[algebraMap R (Localization.AtPrime p)] M'),
      (∀ (x : O) w, ρ (x • w) = x • ρ w) ∧ (∀ w, ρ w = 0 → ∃ q ∉ p, q • w = 0) ∧
      (∀ i (x : O), x • ρ (u i) = algebraMap R (Localization.AtPrime p) (χ x) • ρ (u i)) ∧
      ∀ w : M', (∀ x : O, x • w = algebraMap R (Localization.AtPrime p) (χ x) • w) →
        ∃! c : Fin m → Localization.AtPrime p, w = ∑ i, c i • ρ (u i)) :
    (∀ i (x : O), x • u i = χ x • u i) ∧
      ∀ w : M, (∀ x : O, x • w = χ x • w) → ∃! c : Fin m → R, w = ∑ i, c i • u i := by sorry
