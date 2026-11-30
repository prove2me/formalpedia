-- Prove2me | Theorems.hex_86.hex_bf.Thm_Formalism_ExponentWindows_E_S1_gam_sm_pull
-- name    : Formalism.ExponentWindows.E.S1.gam_sm_pull
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T20:31:54.254506+00:00
-- url     : https://prove2.me/theorems/86bfe0e7-e8cc-43bf-918a-4c8888df6fe8
-- title:
--   S1: gam sm pull
-- statement:
--   The S1 construction uses the gam sm pull property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/DistinguishedUnitIdeals/DistinguishedOrderProofs/SplittingOfPositiveLevel.lean#L144-L150
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/DistinguishedUnitIdeals/DistinguishedOrderProofs/SplittingOfPositiveLevel.lean#L144-L150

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

theorem Formalism.ExponentWindows.E.S1.gam_sm_pull (h1 : ∀ i, ∀ v ∈ L.N i, L.γ i v - v ∈ sm X (L.N i)) (c : ZMod n) (k : ℕ)
    {f : PowerSeries O} (hf : B.γ f ∈ Ideal.span {f}) {v : V} (hv : v ∈ sm f (L.pull c k)) :
    L.γ (c + (k : ZMod n)) v ∈ sm f (L.pull c k) := by sorry
