-- Prove2me | Theorems.hex_c3.hex_09.Thm_PositivityTheory_HtPt_Pdvr_exists_splits
-- name    : PositivityTheory.HtPt.Pdvr.exists_splits
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T23:35:51.556167+00:00
-- url     : https://prove2.me/theorems/c3095d06-21b4-4071-8d16-5255cc4fc850
-- title:
--   Pdvr: exists splits
-- statement:
--   The Pdvr construction uses the exists splits property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/HodgeTatePoints/PdvrExt.lean#L59-L91
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/HodgeTatePoints/PdvrExt.lean#L59-L91

import Mathlib
import Definitions.hex_57.hex_4f.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_PdvrExt
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PositivityTheory PositivityTheory.HtPt PositivityTheory.HtPt.Pdvr
open Polynomial IsLocalRing

theorem PositivityTheory.HtPt.Pdvr.exists_splits (n : ℕ) : ∀ (V : Type) [CommRing V] [IsDomain V]
    [IsDiscreteValuationRing V] (q : (ResidueField V)[X]), q.natDegree = n →
    ∃ (R : Type) (_ : CommRing R) (_ : IsDomain R) (_ : IsDiscreteValuationRing R)
      (f : V →+* R) (_ : IsLocalHom f), Function.Injective f ∧
      (q.map (ResidueField.map f)).Splits := by sorry
