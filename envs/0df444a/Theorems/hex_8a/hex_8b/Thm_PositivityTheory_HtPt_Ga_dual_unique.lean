-- Prove2me | Theorems.hex_8a.hex_8b.Thm_PositivityTheory_HtPt_Ga_dual_unique
-- name    : PositivityTheory.HtPt.Ga.dual_unique
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T10:43:58.387145+00:00
-- url     : https://prove2.me/theorems/8a8b510e-2ff4-55c9-8a69-7eecfcfb29c6
-- title:
--   Ga: dual unique
-- statement:
--   The Ga construction uses the dual unique property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/HodgeTatePoints/DualUnique.lean#L25-L41
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/HodgeTatePoints/DualUnique.lean#L25-L41

import Mathlib
import Definitions.hex_09.hex_d5.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_LeadMinor
import Definitions.hex_9b.hex_25.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_GaGram
import Definitions.hex_17.hex_d6.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_GaSurj
import Definitions.hex_ac.hex_79.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_DualUnique
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.HtPt PositivityTheory.HtPt.Ga
open Module NumberField GlobalTheory.CompanionTheory.Ar.HT TensorProduct
variable {A M : Type} [CommRing A] [AddCommGroup M] [Module A M] {N : ℕ}

theorem PositivityTheory.HtPt.Ga.dual_unique (t : A) (G H Z : Matrix (Fin N) (Fin N) A) (h : G * H = 1 + t • Z)
    (a a' r : Fin N → A) (ha : ∀ j, ∃ z, ∑ l, a l * G l j = r j + t * z)
    (ha' : ∀ j, ∃ z, ∑ l, a' l * G l j = r j + t * z) : ∃ x : Fin N → A, a = a' + t • x := by sorry
