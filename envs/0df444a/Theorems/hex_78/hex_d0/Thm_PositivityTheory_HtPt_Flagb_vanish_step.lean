-- Prove2me | Theorems.hex_78.hex_d0.Thm_PositivityTheory_HtPt_Flagb_vanish_step
-- name    : PositivityTheory.HtPt.Flagb.vanish_step
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T23:25:22.223137+00:00
-- url     : https://prove2.me/theorems/78d0b752-544c-4982-85e1-8ba10dab25fd
-- title:
--   Flagb: vanish step
-- statement:
--   The Flagb construction uses the vanish step property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/HodgeTatePoints/FlagbAlg.lean#L143-L147
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/HodgeTatePoints/FlagbAlg.lean#L143-L147

import Mathlib
import Definitions.hex_3a.hex_45.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_GrIsGenAt
import Definitions.hex_cb.hex_30.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_FlagbAlg
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.HtPt PositivityTheory.HtPt.Flagb
open GlobalTheory.CompanionTheory.Ar
variable {o Ω L : Type} [CommRing o] [Field Ω] [Algebra o Ω] {A : Subalgebra o Ω} [AddCommGroup L] [Module Ω L]

theorem PositivityTheory.HtPt.Flagb.vanish_step {r : ℕ} (b : Fin r → L) (i : ℕ) (w : Module.Dual Ω L) :
    (∀ e ∈ flagStep Ω b i, w e = 0) ↔ ∀ j : Fin r, (j : ℕ) < i → w (b j) = 0 := by sorry
