-- Prove2me | Theorems.hex_c4.hex_42.Thm_Formalism_ExponentWindows_E_IteratedPhiHomomorphisms_lc_smul_mem
-- name    : Formalism.ExponentWindows.E.IteratedPhiHomomorphisms.lc_smul_mem
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T21:30:03.772695+00:00
-- url     : https://prove2.me/theorems/c4422f7b-007f-4857-a5c5-ce66f57e7847
-- title:
--   Iterated Phi Homomorphisms: lc smul mem
-- statement:
--   The Iterated Phi Homomorphisms construction uses the lc smul mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/DistinguishedUnitIdeals/DistinguishedOrderProofs/ArcLiftOfLocalizationData.lean#L35-L39
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/DistinguishedUnitIdeals/DistinguishedOrderProofs/ArcLiftOfLocalizationData.lean#L35-L39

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

theorem Formalism.ExponentWindows.E.IteratedPhiHomomorphisms.lc_smul_mem (B : Base O) (K : ℕ) (D : AddSubgroup V) {d : V} (hd : d ∈ D) :
    B.lc ^ K • d ∈ D := by sorry
