-- Prove2me | Theorems.hex_8c.hex_87.Thm_GlobalTheory_T_isArtinianRing_rB_quot_span_tco_of_isFinCover
-- name    : GlobalTheory.T.isArtinianRing_rB_quot_span_tco_of_isFinCover
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T20:55:27.256219+00:00
-- url     : https://prove2.me/theorems/8c87e4e7-6707-50e1-a0ad-b7fbebec4b68
-- title:
--   T: is Artinian Ring r B quot span tco of is Fin Cover
-- statement:
--   The T construction uses the is Artinian Ring r B quot span tco of is Fin Cover property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/IsArtinianRingFibQuotStatement.lean#L7-L10
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/IsArtinianRingFibQuotStatement.lean#L7-L10

import Mathlib
import Definitions.hex_57.hex_26.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IsArtinianRingFibQuot
import Mathlib
import Definitions.hex_4a.hex_86.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_TcoMem
import Definitions.hex_c5.hex_89.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IsArtinianRingFibQuotStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.PD
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.isArtinianRing_rB_quot_span_tco_of_isFinCover : ∀ (k K : Type) [Field k] [Field K] [Algebra k K] (F : Type) [Field F] [Algebra k F] [Algebra F K]
    [IsScalarTower k F K] (d : ℕ) (x : Fin (d + 1) → F), IsFinCover k K x →
    IsArtinianRing (rB k K x {0} ⧸ Ideal.span (Set.range fun j : Fin d => (⟨_, tco_mem k K x j⟩ : rB k K x {0}))) := by sorry
