-- Prove2me | Theorems.hex_c0.hex_12.Thm_Formalism_ExponentWindows_G_SlopeTestRemainingChoices_grd_cst
-- name    : Formalism.ExponentWindows.G.SlopeTestRemainingChoices.grd_cst
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T22:26:43.040476+00:00
-- url     : https://prove2.me/theorems/c0122c77-fad3-5d3c-926f-f4f4a5eea61c
-- title:
--   Slope Test Remaining Choices: grd cst
-- statement:
--   The Slope Test Remaining Choices construction uses the grd cst property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/DistinguishedUnitIdeals/DistinguishedOrderProofs/Graded.lean#L461-L468
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/DistinguishedUnitIdeals/DistinguishedOrderProofs/Graded.lean#L461-L468

import Mathlib
import Definitions.hex_13.hex_82.Def_Formalism_DistinguishedUnitIdeals_ExistsConstOfInvariantMod
import Definitions.hex_98.hex_ed.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_Graded
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.ExponentWindows Formalism.ExponentWindows.G
open TensorProduct SlopeTestRemainingChoices
open Formalism.ExponentWindows.G.SlopeTestRemainingChoices
variable {LL Ks Δ D : Type} [Field LL] [CommRing Ks] [Algebra LL Ks] [AddCommGroup D] [Module LL D]

theorem Formalism.ExponentWindows.G.SlopeTestRemainingChoices.grd_cst (τ : Ks ≃ₐ[LL] Ks) (a : LLˣ) (d : D) : grd τ a (cstD Ks d) = cstD Ks d := by sorry
