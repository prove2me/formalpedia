-- Prove2me | Theorems.hex_d5.hex_7f.Thm_Formalism_ExponentWindows_E_S1_phiIt_stable
-- name    : Formalism.ExponentWindows.E.S1.phiIt_stable
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T04:09:30.195287+00:00
-- url     : https://prove2.me/theorems/d57f7256-da33-4767-b0d9-6165850c75d1
-- title:
--   S1: phi It stable
-- statement:
--   The S1 construction uses the phi It stable property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/DistinguishedUnitIdeals/DistinguishedOrderProofs/SplittingOfPositiveLevel.lean#L160-L171
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/DistinguishedUnitIdeals/DistinguishedOrderProofs/SplittingOfPositiveLevel.lean#L160-L171

import Mathlib
import Definitions.hex_d2.hex_3b.Def_Formalism_DistinguishedUnitIdeals_StatementE
import Definitions.hex_bb.hex_16.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_SplittingOfPositiveLevel
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.ExponentWindows Formalism.ExponentWindows.E
open PowerSeries
open Formalism.ExponentWindows.E.S1
variable {O : Type} [CommRing O] {B : Base O} {n : ℕ} {V : Type} [AddCommGroup V]
  [Module (PowerSeries O) V]
variable (L : Lat B n V)

theorem Formalism.ExponentWindows.E.S1.phiIt_stable {M : ℕ}
    (h2 : ∀ i, ∀ v ∈ sm (X ^ M) (L.N (i - 1)), L.φ i v ∈ sm (X ^ M) (L.N i))
    (i i' : ZMod n) (k : ℕ) (h : i' = i + (k : ZMod n)) {v : V} (hv : v ∈ sm (X ^ M) (L.N i)) :
    L.phiIt i k v ∈ sm (X ^ M) (L.N i') := by sorry
