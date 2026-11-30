-- Prove2me | Theorems.hex_8b.hex_de.Thm_Formalism_ExponentWindows_E_IteratedPhiHomomorphisms_polyAct_map
-- name    : Formalism.ExponentWindows.E.IteratedPhiHomomorphisms.polyAct_map
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T21:32:40.293303+00:00
-- url     : https://prove2.me/theorems/8bde69fd-230e-4bee-acac-29184452fefb
-- title:
--   Iterated Phi Homomorphisms: poly Act map
-- statement:
--   The Iterated Phi Homomorphisms construction uses the poly Act map property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/DistinguishedUnitIdeals/DistinguishedOrderProofs/ArcLiftOfLocalizationData.lean#L46-L57
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/DistinguishedUnitIdeals/DistinguishedOrderProofs/ArcLiftOfLocalizationData.lean#L46-L57

import Mathlib
import Definitions.hex_61.hex_ac.Def_Formalism_DistinguishedUnitIdeals_ArcLiftOfLocalizationData
import Definitions.hex_9d.hex_f8.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_ArcLiftOfLocalizationData
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.ExponentWindows Formalism.ExponentWindows.E Formalism.ExponentWindows.E.IteratedPhiHomomorphisms
open PowerSeries
variable {O : Type} [CommRing O]
variable {V V' : Type} [AddCommGroup V] [Module (PowerSeries O) V] [AddCommGroup V']
  [Module (PowerSeries O) V']

theorem Formalism.ExponentWindows.E.IteratedPhiHomomorphisms.polyAct_map (f : V →ₗ[PowerSeries O] V') (γ : V →+ V) (γ' : V' →+ V')
    (hf : ∀ v, f (γ v) = γ' (f v)) (P : Polynomial O) (v : V) :
    f (polyAct P γ v) = polyAct P γ' (f v) := by sorry
