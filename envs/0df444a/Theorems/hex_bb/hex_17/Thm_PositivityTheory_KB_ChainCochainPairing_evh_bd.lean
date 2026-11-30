-- Prove2me | Theorems.hex_bb.hex_17.Thm_PositivityTheory_KB_ChainCochainPairing_evh_bd
-- name    : PositivityTheory.KB.ChainCochainPairing.evh_bd
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T16:00:06.098302+00:00
-- url     : https://prove2.me/theorems/bb17d1fc-6322-570d-b162-f96aabdbf18a
-- title:
--   Chain Cochain Pairing: evh bd
-- statement:
--   The Chain Cochain Pairing construction uses the evh bd property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LiteratureResults/KTheoryStability/ReductionBoundsTorsion/EvaluationSums/EvhEqSum.lean#L30-L46
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LiteratureResults/KTheoryStability/ReductionBoundsTorsion/EvaluationSums/EvhEqSum.lean#L30-L46

import Definitions.hex_85.hex_6e.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_ActLPos
import Definitions.hex_45.hex_01.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_EvaluationSums_SuccAboveSuccEqCons
import Definitions.hex_27.hex_c9.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_EvaluationSums_EvhEqSum
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.KB PositivityTheory.KB.ChainCochainPairing
variable {G : Type} [Group G]

theorem PositivityTheory.KB.ChainCochainPairing.evh_bd {m : ℕ} (Φ : (Fin (m + 1) → G) → ℝ) (hΦ : ∀ (a : G) p, Φ (fun j => a * p j) = Φ p)
    (w : Chn G (m + 1)) : evh Φ (bd G m w) = evh (dC Φ) w := by sorry
