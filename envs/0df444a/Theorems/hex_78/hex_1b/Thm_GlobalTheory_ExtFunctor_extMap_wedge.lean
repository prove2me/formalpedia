-- Prove2me | Theorems.hex_78.hex_1b.Thm_GlobalTheory_ExtFunctor_extMap_wedge
-- name    : GlobalTheory.ExtFunctor.extMap_wedge
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T21:29:41.923227+00:00
-- url     : https://prove2.me/theorems/781bbdad-745a-4acb-b813-1262af03a685
-- title:
--   Ext Functor: ext Map wedge
-- statement:
--   The Ext Functor construction uses the ext Map wedge property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExtMapComp.lean#L154-L163
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExtMapComp.lean#L154-L163

import Mathlib
import Definitions.hex_eb.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExtMapApply
import Definitions.hex_1c.hex_27.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExtMapComp
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory Set GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe GlobalTheory.TorsionForm
open scoped ContDiff
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.ExtFunctor
variable {m : ℕ}

theorem GlobalTheory.ExtFunctor.extMap_wedge (φ : Matrix (Fin m) (Fin m) ℂ) (i : Fin m) (w : Ext m) :
    extMap φ (wedge i w) = wedgeVec (φ i) (extMap φ w) := by sorry
