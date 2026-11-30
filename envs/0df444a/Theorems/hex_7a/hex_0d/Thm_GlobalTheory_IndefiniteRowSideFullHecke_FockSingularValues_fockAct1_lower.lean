-- Prove2me | Theorems.hex_7a.hex_0d.Thm_GlobalTheory_IndefiniteRowSideFullHecke_FockSingularValues_fockAct1_lower
-- name    : GlobalTheory.IndefiniteRowSideFullHecke.FockSingularValues.fockAct1_lower
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T13:57:01.237188+00:00
-- url     : https://prove2.me/theorems/7a0d7d30-645b-5571-b5b0-4469c39eb72d
-- title:
--   Fock Singular Values: fock Act1 lower
-- statement:
--   The Fock Singular Values construction uses the fock Act1 lower property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/TorsionBlocks/FockSingularValues.lean#L32-L49
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/TorsionBlocks/FockSingularValues.lean#L32-L49

import Mathlib
import Definitions.hex_5f.hex_77.Def_Formalism_LocalRingCardinality_DataTheta
import Definitions.hex_b8.hex_3b.Def_Development_AbelianVarietyTheory_BlockTheory_TorsionBlocks_FockSingularValues
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.IndefiniteRowSideFullHecke GlobalTheory.IndefiniteRowSideFullHecke.FockSingularValues
open Formalism.BasicNotions.TH

theorem GlobalTheory.IndefiniteRowSideFullHecke.FockSingularValues.fockAct1_lower {p q n : ℕ} (a : Fin p) (b : Fin q) (Φ : Pol p q n 0) :
    fockAct1 p q n 0 (Eab (Sum.inr b) (Sum.inl a)) Φ = -lowerOp n a b Φ := by sorry
