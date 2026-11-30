-- Prove2me | Theorems.hex_4b.hex_98.Thm_GlobalTheory_Et_H0_main
-- name    : GlobalTheory.Et.H0.main
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T20:50:46.048314+00:00
-- url     : https://prove2.me/theorems/4b9817d6-1375-5f20-a1de-b30aca63daec
-- title:
--   H0: main
-- statement:
--   The H0 construction uses the main property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/YonedaAddNaturalityLeft.lean#L96-L100
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/YonedaAddNaturalityLeft.lean#L96-L100

import Mathlib
import Definitions.hex_d9.hex_6e.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_IsMatrixForm
import Definitions.hex_bc.hex_df.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_YonedaAddNaturalityLeft
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.Et
open GlobalTheory GlobalTheory.Et GlobalTheory.Et.H0
variable (R : Type) [CommRing R] [TopologicalSpace R] [IsTopologicalRing R]

theorem GlobalTheory.Et.H0.main :
    Presheaf.IsSheaf Scheme.proetaleTopology.{0} (coefPre R) ∧
      ∃ e : ∀ X : Scheme.{0}, H R 0 X ≃ₗ[R] C(X, R),
        ∀ {X Y : Scheme.{0}} (f : X ⟶ Y) (x : H R 0 Y), e X (pull R 0 f x) = (e Y x).comp f.base.hom := by sorry
