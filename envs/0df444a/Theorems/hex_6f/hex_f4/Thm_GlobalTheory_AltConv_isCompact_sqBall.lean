-- Prove2me | Theorems.hex_6f.hex_f4.Thm_GlobalTheory_AltConv_isCompact_sqBall
-- name    : GlobalTheory.AltConv.isCompact_sqBall
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T20:16:15.107679+00:00
-- url     : https://prove2.me/theorems/6ff4b104-6b43-5e1c-954d-9de7bef4b91b
-- title:
--   Alt Conv: is Compact sq Ball
-- statement:
--   The Alt Conv construction uses the is Compact sq Ball property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsUnitOneAddOfSq.lean#L152-L156
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsUnitOneAddOfSq.lean#L152-L156

import Mathlib
import Definitions.hex_2a.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OneMemBand
import Definitions.hex_fe.hex_84.Def_GroundTheory_AutomorphicForms_CuspidalDiscreteness_ExistsNormRconvLeSiegel
import Definitions.hex_75.hex_0d.Def_GroundTheory_AutomorphicForms_ReductionSiegel
import Definitions.hex_e5.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsUnitOneAddOfSq
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField MeasureTheory GlobalTheory.CuspRep GlobalTheory.HCF Topology
open scoped ContDiff
noncomputable section
open GlobalTheory GlobalTheory.AltConv
open GroundTheory.Automorphic
variable {E : Type} [Field E] [NumberField E] {a : ℕ}

theorem GlobalTheory.AltConv.isCompact_sqBall (r : ℝ) : IsCompact (sqBall (E := E) (a := a) r) := by sorry
