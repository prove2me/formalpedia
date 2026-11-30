-- Prove2me | Theorems.hex_4c.hex_1f.Thm_GlobalTheory_ExtFunctor_key
-- name    : GlobalTheory.ExtFunctor.key
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T21:29:45.459606+00:00
-- url     : https://prove2.me/theorems/4c1f5b45-b411-4641-a1e9-1bf2557c293d
-- title:
--   Ext Functor: key
-- statement:
--   The Ext Functor construction uses the key property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExtMapComp.lean#L97-L127
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExtMapComp.lean#L97-L127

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

theorem GlobalTheory.ExtFunctor.key (φ : Matrix (Fin m) (Fin m) ℂ) (S : Finset (Fin m)) : ∀ i,
    (i ∈ S → wedgeVec (φ i) (genProd φ S) = 0) ∧
    (i ∉ S → genProd φ (insert i S) = sgn i S • wedgeVec (φ i) (genProd φ S)) := by sorry
