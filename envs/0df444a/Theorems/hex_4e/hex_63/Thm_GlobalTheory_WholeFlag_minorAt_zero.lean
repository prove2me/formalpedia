-- Prove2me | Theorems.hex_4e.hex_63.Thm_GlobalTheory_WholeFlag_minorAt_zero
-- name    : GlobalTheory.WholeFlag.minorAt_zero
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T07:51:59.156102+00:00
-- url     : https://prove2.me/theorems/4e63b071-b3ed-58a9-8d9f-f236f6d0ab57
-- title:
--   Whole Flag: minor At zero
-- statement:
--   The Whole Flag construction uses the minor At zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MinorAtZero.lean#L16-L18
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MinorAtZero.lean#L16-L18

import Mathlib
import Definitions.hex_36.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HalfFlag
import Definitions.hex_a0.hex_06.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MinorAtZero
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
open CategoryTheory AlgebraicGeometry NumberField IsDedekindDomain ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open Formalism.BasicNotions GlobalTheory GlobalTheory.Cartier GlobalTheory.CechPic GlobalTheory.ProjVar GlobalTheory.TrueGeo GlobalTheory.Mean4O GlobalTheory.CoverNorm GlobalTheory.ShFam.Pad GlobalTheory.TrivFlag
open GlobalTheory GlobalTheory.WholeFlag

theorem GlobalTheory.WholeFlag.minorAt_zero {K : Type} [CommRing K] {n g : ℕ} (H : Matrix (Fin n) (Fin g) K) (σ : Fin 0 → Fin n) :
    minorAt H 0 (Nat.zero_le g) σ = 1 := by sorry
