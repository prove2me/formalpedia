-- Prove2me | Theorems.hex_4b.hex_dd.Thm_Formalism_ExponentWindows_G_SlopeTestRemainingChoices_PPoly_map
-- name    : Formalism.ExponentWindows.G.SlopeTestRemainingChoices.PPoly_map
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T22:31:28.534671+00:00
-- url     : https://prove2.me/theorems/4bdd5a2b-dd62-41ba-af7c-487bdfb45c25
-- title:
--   Slope Test Remaining Choices: PPoly map
-- statement:
--   The Slope Test Remaining Choices construction uses the PPoly map property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/DistinguishedUnitIdeals/DistinguishedOrderProofs/Graded.lean#L969-L977
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/DistinguishedUnitIdeals/DistinguishedOrderProofs/Graded.lean#L969-L977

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

theorem Formalism.ExponentWindows.G.SlopeTestRemainingChoices.PPoly_map {R R' : Type} [CommRing R] [CommRing R'] (φ : R →+* R') (u : Rˣ) (ℓ E : ℕ)
    (JS : Finset ℤ) : (PPoly u ℓ E JS).map φ = PPoly (Units.map (φ : R →* R') u) ℓ E JS := by sorry
