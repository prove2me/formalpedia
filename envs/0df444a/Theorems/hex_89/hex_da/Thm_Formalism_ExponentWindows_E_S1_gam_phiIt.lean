-- Prove2me | Theorems.hex_89.hex_da.Thm_Formalism_ExponentWindows_E_S1_gam_phiIt
-- name    : Formalism.ExponentWindows.E.S1.gam_phiIt
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T04:00:35.297736+00:00
-- url     : https://prove2.me/theorems/89da5d6f-c285-49ec-8cdd-356455330e38
-- title:
--   S1: gam phi It
-- statement:
--   The S1 construction uses the gam phi It property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/DistinguishedUnitIdeals/DistinguishedOrderProofs/SplittingOfPositiveLevel.lean#L103-L110
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/DistinguishedUnitIdeals/DistinguishedOrderProofs/SplittingOfPositiveLevel.lean#L103-L110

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

theorem Formalism.ExponentWindows.E.S1.gam_phiIt (i i' : ZMod n) (k : ℕ) (h : i' = i + (k : ZMod n)) (v : V) :
    L.γ i' (L.phiIt i k v) = L.phiIt i k (L.γ i v) := by sorry
