-- Prove2me | Theorems.hex_5d.hex_24.Thm_PositivityTheory_RL_SeminormBoundRestriction_exists_compact_open
-- name    : PositivityTheory.RL.SeminormBoundRestriction.exists_compact_open
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T12:04:58.169783+00:00
-- url     : https://prove2.me/theorems/5d24abf5-8c18-5c8c-a906-49863c0e4574
-- title:
--   Seminorm Bound Restriction: exists compact open
-- statement:
--   The Seminorm Bound Restriction construction uses the exists compact open property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/GaussianSeminormBounds/RealSeminormFiltration/RLActs.lean#L13-L20
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/GaussianSeminormBounds/RealSeminormFiltration/RLActs.lean#L13-L20

import Mathlib
import Definitions.hex_8a.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsFockMap
import Definitions.hex_b3.hex_81.Def_Development_WeilBound_CoreStatements_GaussianSeminormBounds_RealSeminormFiltration_RLActs
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.RealLift
open PositivityTheory PositivityTheory.RL PositivityTheory.RL.SeminormBoundRestriction
variable {F : Type} [Field F] [NumberField F] {κ : Type} [Fintype κ]

theorem PositivityTheory.RL.SeminormBoundRestriction.exists_compact_open : ∃ U : Set (Af F), IsCompact U ∧ IsOpen U ∧ U.Nonempty := by sorry
