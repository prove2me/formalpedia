-- Prove2me | Theorems.hex_cb.hex_e1.Thm_GlobalTheory_NCyc_pushAct_inertia
-- name    : GlobalTheory.NCyc.pushAct_inertia
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-02T23:21:36.226417+00:00
-- url     : https://prove2.me/theorems/cbe1ea26-d7ac-5697-a7b7-c9d56e08bfb2
-- title:
--   NCyc: push Act inertia
-- statement:
--   The NCyc construction uses the push Act inertia property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/GaloisGeometry/IsSepClosedResidueFieldPowerSeriesComplex.lean#L257-L261
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/GaloisGeometry/IsSepClosedResidueFieldPowerSeriesComplex.lean#L257-L261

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

theorem GlobalTheory.NCyc.pushAct_inertia {X' : Scheme.{0}} (π : X' ⟶ X) {G : Type} [Group G] (ρ : G →* End X')
    (hρ : ∀ g, ρ g ≫ π = π) (n : ℕ) (x : SpecialPoint p) (L : StrictLoc X x.1) (g : G) (σ : K ≃ₐ[O] K) :
    (pushAct R K p π ρ hρ n x L g).comp (pushInertia R K p π n x L σ) =
      (pushInertia R K p π n x L σ).comp (pushAct R K p π ρ hρ n x L g) := by sorry
