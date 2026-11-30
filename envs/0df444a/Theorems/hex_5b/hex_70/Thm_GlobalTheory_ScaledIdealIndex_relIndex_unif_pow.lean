-- Prove2me | Theorems.hex_5b.hex_70.Thm_GlobalTheory_ScaledIdealIndex_relIndex_unif_pow
-- name    : GlobalTheory.ScaledIdealIndex.relIndex_unif_pow
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T11:05:12.432849+00:00
-- url     : https://prove2.me/theorems/5b70653b-f02c-4ae2-bac3-00b014f56ae5
-- title:
--   Scaled Ideal Index: rel Index unif pow
-- statement:
--   The Scaled Ideal Index construction uses the rel Index unif pow property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/RelIndexScaledMaxIdeal.lean#L69-L90
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/RelIndexScaledMaxIdeal.lean#L69-L90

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

theorem GlobalTheory.ScaledIdealIndex.relIndex_unif_pow (ϖ : kˣ) (hϖ : valuation k (ϖ : k) = uniformizer k) (n : ℕ) :
    (L.comap (AddMonoidHom.mulLeft ((ϖ ^ (-(n : ℤ)) : kˣ) : k))).relIndex L = resCard k ^ n := by sorry
