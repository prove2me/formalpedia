-- Prove2me | Theorems.hex_ae.hex_6c.Thm_GlobalTheory_LFun_IntPtsUnitary_coe_GLint
-- name    : GlobalTheory.LFun.IntPtsUnitary.coe_GLint
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T11:00:08.254765+00:00
-- url     : https://prove2.me/theorems/ae6cb7ec-4345-5aac-8dde-82a0743af292
-- title:
--   Int Pts Unitary: coe GLint
-- statement:
--   The Int Pts Unitary construction uses the coe GLint property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/IsOpenIsCompactUnitaryIntegralPoints.lean#L12-L15
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/IsOpenIsCompactUnitaryIntegralPoints.lean#L12-L15

import Mathlib
import Definitions.hex_63.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_HeckeVecMemFixed
import Definitions.hex_18.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsOpenIsCompactUnitaryIntegralPoints
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.UG GlobalTheory.PRep GlobalTheory.LFun
open GlobalTheory GlobalTheory.LFun GlobalTheory.LFun.IntPtsUnitary
variable {L : Type} [Field L] [TopologicalSpace L] [IsTopologicalRing L] {n : Type} [Fintype n] [DecidableEq n]
omit [TopologicalSpace L] [IsTopologicalRing L]

theorem GlobalTheory.LFun.IntPtsUnitary.coe_GLint (O : Subring L) : (GLint n O : Set (GL n L)) =
    {g : GL n L | ∀ i j, (g : Matrix n n L) i j ∈ O} ∩ {g : GL n L | ∀ i j, ((g⁻¹ : GL n L) : Matrix n n L) i j ∈ O} := by sorry
