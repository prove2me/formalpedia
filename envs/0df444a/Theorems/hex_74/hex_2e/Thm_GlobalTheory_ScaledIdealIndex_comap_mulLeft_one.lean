-- Prove2me | Theorems.hex_74.hex_2e.Thm_GlobalTheory_ScaledIdealIndex_comap_mulLeft_one
-- name    : GlobalTheory.ScaledIdealIndex.comap_mulLeft_one
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T09:58:12.000927+00:00
-- url     : https://prove2.me/theorems/742e943b-eccb-4b7a-86b1-dc743ae2a41b
-- title:
--   Scaled Ideal Index: comap mul Left one
-- statement:
--   The Scaled Ideal Index construction uses the comap mul Left one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/RelIndexScaledMaxIdeal.lean#L40-L41
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/RelIndexScaledMaxIdeal.lean#L40-L41

import Mathlib
import Definitions.hex_90.hex_ba.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_IsCoType
import Definitions.hex_a4.hex_67.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_RelIndexScaledMaxIdeal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ValuativeRel GlobalTheory.SplitWeil
open GlobalTheory GlobalTheory.ScaledIdealIndex
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
variable (L : AddSubgroup k) (hL : ∀ x, x ∈ L ↔ valuation k x < 1)
include hL

theorem GlobalTheory.ScaledIdealIndex.comap_mulLeft_one : L.comap (AddMonoidHom.mulLeft ((1 : kˣ) : k)) = L := by sorry
