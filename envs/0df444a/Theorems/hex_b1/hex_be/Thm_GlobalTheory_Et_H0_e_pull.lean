-- Prove2me | Theorems.hex_b1.hex_be.Thm_GlobalTheory_Et_H0_e_pull
-- name    : GlobalTheory.Et.H0.e_pull
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T20:50:38.504283+00:00
-- url     : https://prove2.me/theorems/b1be57e8-b6ad-58a0-a495-a2dc0ea03d06
-- title:
--   H0: e pull
-- statement:
--   The H0 construction uses the e pull property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/YonedaAddNaturalityLeft.lean#L71-L94
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/YonedaAddNaturalityLeft.lean#L71-L94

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

theorem GlobalTheory.Et.H0.e_pull {X Y : Scheme.{0}} (f : X ⟶ Y) (x : H R 0 Y) :
    e R X (pull R 0 f x) = (e R Y x).comp f.base.hom := by sorry
