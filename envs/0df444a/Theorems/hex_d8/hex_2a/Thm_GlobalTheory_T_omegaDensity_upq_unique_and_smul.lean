-- Prove2me | Theorems.hex_d8.hex_2a.Thm_GlobalTheory_T_omegaDensity_upq_unique_and_smul
-- name    : GlobalTheory.T.omegaDensity_upq_unique_and_smul
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T02:45:34.840459+00:00
-- url     : https://prove2.me/theorems/d82ad98e-795e-52e7-a31b-e09bc13b0fd0
-- title:
--   T: omega Density upq unique and smul
-- statement:
--   The T construction uses the omega Density upq unique and smul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/OmegaDensityUpqUniqueAndSmulStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/OmegaDensityUpqUniqueAndSmulStatement.lean#L7-L8

import Mathlib
import Definitions.hex_21.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_OmegaDensityUpqUniqueAndSmul
import Definitions.hex_a1.hex_b1.Def_Formalism_LocalRingCardinality_DataCD
import Definitions.hex_3f.hex_f5.Def_Formalism_SatakeDualWeyl_KpqSubgroupCompact
import Definitions.hex_3d.hex_45.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_OmegaDensityUpqUniqueAndSmulStatement
import Theorems.hex_7f.hex_fe.Thm_Formalism_UG_Final_KpqSubgroupCompact

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions MeasureTheory Filter Topology Matrix
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.omegaDensity_upq_unique_and_smul : ∀ (P Q : ℕ) (μ : Measure (UpqT P Q)) (c : ENNReal), OmegaDensity μ c → (∀ c', OmegaDensity μ c' → c' = c) ∧ ∀ a : NNReal, OmegaDensity ((a : ENNReal) • μ) (a * c) := by sorry
