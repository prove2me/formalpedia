-- Prove2me | Theorems.hex_9c.hex_76.Thm_UpperTheory_Cb_restrInj
-- name    : UpperTheory.Cb.restrInj
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-02T15:41:24.785169+00:00
-- url     : https://prove2.me/theorems/9c761f20-83ef-5947-9ff6-f42674de4d55
-- title:
--   Cb: restr Inj
-- statement:
--   The Cb construction uses the restr Inj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/EtaleClopenDescent/RestrictionInjectiveOfAcyclic.lean#L100-L100
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/EtaleClopenDescent/RestrictionInjectiveOfAcyclic.lean#L100-L100

import Mathlib
import Definitions.hex_73.hex_7b.Def_Development_EtaleCohomology_WeilConjectures_AcycPf
import Definitions.hex_8a.hex_4a.Def_Development_AutomorphicArithmetic_Foundations_EtaleClopenDescent_RestrictionInjectiveOfAcyclic
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite

theorem UpperTheory.Cb.restrInj : LateralTheory.EWeil.AcycPf.RestrInj := by sorry
