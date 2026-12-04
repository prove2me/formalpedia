-- Prove2me | Theorems.hex_6c.hex_90.Thm_GlobalTheory_LowTypeRestriction_exists_sublevel
-- name    : GlobalTheory.LowTypeRestriction.exists_sublevel
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T20:17:01.122143+00:00
-- url     : https://prove2.me/theorems/6c909ec2-1a6d-5379-aa9a-cb74195d9a72
-- title:
--   Low Type Restriction: exists sublevel
-- statement:
--   The Low Type Restriction construction uses the exists sublevel property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsSmoothVecLowKSub.lean#L50-L55
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsSmoothVecLowKSub.lean#L50-L55

import Mathlib
import Definitions.hex_30.hex_4a.Def_Formalism_LocalToGlobal_IndefiniteReal_LinksDefs
import Definitions.hex_64.hex_e1.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_ModularCharacterEqOneOnExpHermitian
import Definitions.hex_be.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ContDiffSetIntegralNat
import Definitions.hex_e2.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsKTypeOfMap
import Definitions.hex_ff.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSmoothVecLowKSub
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix
open scoped ContDiff Topology
open GlobalTheory GlobalTheory.LowTypeRestriction
open Formalism.MainNotions.S GlobalTheory.GardingVec

theorem GlobalTheory.LowTypeRestriction.exists_sublevel {n : ℕ} {U : Set (Matrix (Fin n) (Fin n) ℂ)} (hU : U ∈ 𝓝 (1 : Matrix (Fin n) (Fin n) ℂ)) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ C : Set (Matrix (Fin n) (Fin n) ℂ), IsCompact C ∧ C ⊆ U ∧ ∀ x, distOne x ≤ δ → x ∈ C := by sorry
