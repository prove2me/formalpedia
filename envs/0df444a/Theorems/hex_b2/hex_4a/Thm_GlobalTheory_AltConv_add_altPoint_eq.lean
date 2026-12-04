-- Prove2me | Theorems.hex_b2.hex_4a.Thm_GlobalTheory_AltConv_add_altPoint_eq
-- name    : GlobalTheory.AltConv.add_altPoint_eq
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T20:16:04.882931+00:00
-- url     : https://prove2.me/theorems/b24aa65a-cf0d-5c56-921b-c8358827e5e8
-- title:
--   Alt Conv: add alt Point eq
-- statement:
--   The Alt Conv construction uses the add alt Point eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsUnitOneAddOfSq.lean#L122-L131
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsUnitOneAddOfSq.lean#L122-L131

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

theorem GlobalTheory.AltConv.add_altPoint_eq {m : ℕ} (Y : Fin m → Mat E a) (ε : Fin m → Bool) (v : Lie E a) :
    v + altPoint (fun i => toL (-(Y i * Matrix.of v))) ε = toL ((1 - altPoint Y ε) * Matrix.of v) := by sorry
