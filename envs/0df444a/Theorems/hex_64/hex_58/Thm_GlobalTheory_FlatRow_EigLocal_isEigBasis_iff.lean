-- Prove2me | Theorems.hex_64.hex_58.Thm_GlobalTheory_FlatRow_EigLocal_isEigBasis_iff
-- name    : GlobalTheory.FlatRow.EigLocal.isEigBasis_iff
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T15:36:15.618632+00:00
-- url     : https://prove2.me/theorems/6458cf48-d346-5734-8c71-9e51e79a9b0e
-- title:
--   Eig Local: is Eig Basis iff
-- statement:
--   The Eig Local construction uses the is Eig Basis iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/IsLieEigenbasisOfLocalizationsAtPrime.lean#L94-L101
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/IsLieEigenbasisOfLocalizationsAtPrime.lean#L94-L101

import Mathlib
import Definitions.hex_9c.hex_af.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_FibreIff
import Definitions.hex_bb.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_HomLieEquivScalarTmul
import Definitions.hex_96.hex_94.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_BCRing
import Definitions.hex_03.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsLieEigenbasisOfLocalizationsAtPrime
import Theorems.hex_33.hex_03.Thm_GlobalTheory_FlatDegreeCompare_isEigBasis_iff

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
variable {R R' O : Type} [CommRing R] [CommRing R'] [CommRing O] {f : R →+* R'} {A : Over (Sp R)} {A' : Over (Sp R')}
  [GrpObj A] [GrpObj A'] {φ : A'.left ⟶ A.left}
variable [IsCommMonObj A] [IsCommMonObj A']

theorem GlobalTheory.FlatRow.EigLocal.isEigBasis_iff (a : OAct O A) (χ : O →+* R) {m : ℕ} (v : Fin m → Lie a) :
    EigenvectorLieDegree.IsEigBasis a χ (fun i => (v i).hom) ↔ (∀ i x, x • v i = χ x • v i) ∧
      ∀ w : Lie a, (∀ x, x • w = χ x • w) → ∃! c : Fin m → R, w = ∑ i, c i • v i := by sorry
