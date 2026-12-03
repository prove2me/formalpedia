-- Prove2me | Theorems.hex_b2.hex_31.Thm_GlobalTheory_NCyc_pushAut_inertia
-- name    : GlobalTheory.NCyc.pushAut_inertia
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-02T23:21:46.250925+00:00
-- url     : https://prove2.me/theorems/b231ae23-4b14-50a9-8c10-c03f3e1a14de
-- title:
--   NCyc: push Aut inertia
-- statement:
--   The NCyc construction uses the push Aut inertia property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/GaloisGeometry/IsSepClosedResidueFieldPowerSeriesComplex.lean#L235-L239
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/GaloisGeometry/IsSepClosedResidueFieldPowerSeriesComplex.lean#L235-L239

import Mathlib
import Definitions.hex_d9.hex_6e.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_IsMatrixForm
import Definitions.hex_60.hex_57.Def_Development_AbelianVarietyTheory_BlockTheory_CMModuli_ProjectiveSpaceOverSpec
import Definitions.hex_4c.hex_aa.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_IsSepClosedResidueFieldPowerSeriesComplex
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry IsLocalRing
open GlobalTheory GlobalTheory.NCyc
variable (R : Type) [CommRing R] [TopologicalSpace R] [IsTopologicalRing R]
variable {O : Type} [CommRing O] [HenselianLocalRing O] [IsSepClosed (ResidueField O)] (K : Type) [Field K] [Algebra O K]
variable [IsAlgClosed K] [FaithfulSMul O K] [Algebra.IsAlgebraic O K]
variable {X : Scheme.{0}} (p : X ⟶ Spec (CommRingCat.of O))
variable {p} {Y : Scheme.{0}} {q : Y ⟶ Spec (CommRingCat.of O)}
variable (p)

theorem GlobalTheory.NCyc.pushAut_inertia {X' : Scheme.{0}} (π : X' ⟶ X) (g : X' ⟶ X') (hg : g ≫ π = π) (n : ℕ) (x : SpecialPoint p)
    (L : StrictLoc X x.1) (σ : K ≃ₐ[O] K) :
    (pushAut R K p π g hg n x L).comp (pushInertia R K p π n x L σ) =
      (pushInertia R K p π n x L σ).comp (pushAut R K p π g hg n x L) := by sorry
