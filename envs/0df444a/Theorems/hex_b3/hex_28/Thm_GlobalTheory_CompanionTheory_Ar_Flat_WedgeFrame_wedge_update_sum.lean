-- Prove2me | Theorems.hex_b3.hex_28.Thm_GlobalTheory_CompanionTheory_Ar_Flat_WedgeFrame_wedge_update_sum
-- name    : GlobalTheory.CompanionTheory.Ar.Flat.WedgeFrame.wedge_update_sum
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T09:46:28.1527+00:00
-- url     : https://prove2.me/theorems/b328c561-88a5-45e7-a15f-e8f92277dd69
-- title:
--   Wedge Frame: wedge update sum
-- statement:
--   The Wedge Frame construction uses the wedge update sum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/ExistsUnitWedge.lean#L67-L75
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/ExistsUnitWedge.lean#L67-L75

import Mathlib
import Definitions.hex_25.hex_82.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsUnitWedge
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Flat GlobalTheory.CompanionTheory.Ar.Flat.WedgeFrame

theorem GlobalTheory.CompanionTheory.Ar.Flat.WedgeFrame.wedge_update_sum {Ω E : Type} [Field Ω] [AddCommGroup E] [Module Ω E] {p : ℕ}
    (b : Fin p → E) (c : Fin p → Ω) (j : Fin p) :
    exteriorPower.ιMulti Ω p (Function.update b j (∑ k, c k • b k)) =
      c j • exteriorPower.ιMulti Ω p b := by sorry
