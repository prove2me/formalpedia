-- Prove2me | Theorems.hex_93.hex_a0.Thm_GlobalTheory_ThetaGLRank_om_mem_rkSub
-- name    : GlobalTheory.ThetaGLRank.om_mem_rkSub
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T16:40:43.661317+00:00
-- url     : https://prove2.me/theorems/93a05feb-cb7b-5fdb-9732-1bb568428b53
-- title:
--   Theta GLRank: om mem rk Sub
-- statement:
--   The Theta GLRank construction uses the om mem rk Sub property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/RkSubSuccLe.lean#L40-L47
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/RkSubSuccLe.lean#L40-L47

import Mathlib
import Definitions.hex_cf.hex_00.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DiscreteSeriesHermitianUnique
import Definitions.hex_95.hex_45.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisGeometry__HypothesesAbsDet_6833bb21ab80e2a5
import Definitions.hex_ad.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsSubAug
import Definitions.hex_b7.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_RkSubSuccLe
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.SplitWeil GlobalTheory.ThetaGLSub
open GlobalTheory GlobalTheory.ThetaGLRank
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] {n m : ℕ}

theorem GlobalTheory.ThetaGLRank.om_mem_rkSub (ρ : ℕ) (g : GL (Fin m) k) {Φ : Matrix (Fin n) (Fin m) k → ℂ}
    (h : Φ ∈ rkSub k n m ρ) : om 1 g (1 : GL (Fin n) k) Φ ∈ rkSub k n m ρ := by sorry
