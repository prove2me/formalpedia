-- Prove2me | Theorems.hex_ba.hex_91.Thm_GlobalTheory_BranchTop_supp_sub
-- name    : GlobalTheory.BranchTop.supp_sub
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T20:32:23.727987+00:00
-- url     : https://prove2.me/theorems/ba919905-62b1-5721-9a7d-1e039301eb49
-- title:
--   Branch Top: supp sub
-- statement:
--   The Branch Top construction uses the supp sub property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LieCommutatorActionInvariant.lean#L40-L43
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LieCommutatorActionInvariant.lean#L40-L43

import Mathlib
import Definitions.hex_5f.hex_77.Def_Formalism_LocalRingCardinality_DataTheta
import Definitions.hex_ef.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LieCommutatorActionInvariant
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.BranchTop
open Formalism.BasicNotions.TH
variable {R S : ℕ}

theorem GlobalTheory.BranchTop.supp_sub {Z : Ix R S → Ix R S → Prop} {X Y : Mat R S} (hX : Supp Z X) (hY : Supp Z Y) :
    Supp Z (X - Y) := by sorry
