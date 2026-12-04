-- Prove2me | Theorems.hex_ad.hex_a7.Thm_GlobalTheory_AltConv_norm_toL_altPoint_le
-- name    : GlobalTheory.AltConv.norm_toL_altPoint_le
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T20:20:16.318392+00:00
-- url     : https://prove2.me/theorems/ada7284d-fcfb-5a14-80ff-55275937d4d7
-- title:
--   Alt Conv: norm to L alt Point le
-- statement:
--   The Alt Conv construction uses the norm to L alt Point le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsUnitOneAddOfSq.lean#L109-L120
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsUnitOneAddOfSq.lean#L109-L120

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

theorem GlobalTheory.AltConv.norm_toL_altPoint_le {m : ℕ} {Y : Fin m → Mat E a} {R : ℝ} (hR : ∀ i, ‖toL (Y i)‖ ≤ R)
    (ε : Fin m → Bool) : ‖toL (altPoint Y ε)‖ ≤ m * R := by sorry
