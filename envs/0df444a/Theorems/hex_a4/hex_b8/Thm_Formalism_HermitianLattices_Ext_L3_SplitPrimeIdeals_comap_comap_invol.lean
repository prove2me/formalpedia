-- Prove2me | Theorems.hex_a4.hex_b8.Thm_Formalism_HermitianLattices_Ext_L3_SplitPrimeIdeals_comap_comap_invol
-- name    : Formalism.HermitianLattices.Ext.L3.SplitPrimeIdeals.comap_comap_invol
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-25T11:40:18.617554+00:00
-- url     : https://prove2.me/theorems/a4b85c91-287f-485d-8e4c-41dd5c794696
-- title:
--   Split Prime Ideals: comap comap invol
-- statement:
--   The Split Prime Ideals construction uses the comap comap invol property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/GL3MeanSquares/GenusMeanAsymptotics/UnimodularClassRepresentatives/NotIsPrimeMapOfSplit.lean#L14-L16
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/GL3MeanSquares/GenusMeanAsymptotics/UnimodularClassRepresentatives/NotIsPrimeMapOfSplit.lean#L14-L16

import Mathlib
import Definitions.hex_a0.hex_9e.Def_Lemmata_GeneralBFactSecondVariant_Imports
import Definitions.hex_9a.hex_14.Def_Formalism_GL3MeanSquares_GenusMeanAsymptotics_UnimodularClassRepresentatives_NotIsPrimeMapOfSplit
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.HermitianLattices Formalism.HermitianLattices.Ext Formalism.HermitianLattices.Ext.L3 Formalism.HermitianLattices.Ext.L3.SplitPrimeIdeals
variable {A B : Type*} [CommRing A] [CommRing B] {ι : A →+* B} {σ : B →+* B}

theorem Formalism.HermitianLattices.Ext.L3.SplitPrimeIdeals.comap_comap_invol (hσ : ∀ x, σ (σ x) = x) (P : Ideal B) : (P.comap σ).comap σ = P := by sorry
