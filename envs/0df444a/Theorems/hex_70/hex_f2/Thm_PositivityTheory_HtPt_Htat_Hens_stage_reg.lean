-- Prove2me | Theorems.hex_70.hex_f2.Thm_PositivityTheory_HtPt_Htat_Hens_stage_reg
-- name    : PositivityTheory.HtPt.Htat.Hens.stage_reg
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-02T09:39:52.44148+00:00
-- url     : https://prove2.me/theorems/70f25f0f-9368-5528-8837-4d999ae176b3
-- title:
--   Hens: stage reg
-- statement:
--   The Hens construction uses the stage reg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/HodgeTatePoints/HtatHens.lean#L56-L71
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/HodgeTatePoints/HtatHens.lean#L56-L71

import Mathlib
import Definitions.hex_0e.hex_71.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_HtatHensA
import Definitions.hex_aa.hex_61.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_HtatHens
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PositivityTheory PositivityTheory.HtPt PositivityTheory.HtPt.Htat PositivityTheory.HtPt.Htat.Hens
open CategoryTheory Polynomial IsLocalRing TensorProduct
variable {R : Type} [CommRing R] [IsDomain R] {S : Type} [CommRing S] [Algebra R S] [Algebra.Etale R S]

theorem PositivityTheory.HtPt.Htat.Hens.stage_reg (x : S ⊗[R] FractionRing R) : ∃ z, x * x * z = x := by sorry
