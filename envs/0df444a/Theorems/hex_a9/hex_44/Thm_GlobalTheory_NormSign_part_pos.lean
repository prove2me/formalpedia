-- Prove2me | Theorems.hex_a9.hex_44.Thm_GlobalTheory_NormSign_part_pos
-- name    : GlobalTheory.NormSign.part_pos
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T00:58:48.102133+00:00
-- url     : https://prove2.me/theorems/a9445e85-b18e-558f-9c6c-edf35ceb3a5a
-- title:
--   Norm Sign: part pos
-- statement:
--   The Norm Sign construction uses the part pos property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/QuadraticCharNegOne.lean#L252-L303
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/QuadraticCharNegOne.lean#L252-L303

import Mathlib
import Definitions.hex_bc.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NormSumPairRankZeroOfCurveCoordNorm
import Definitions.hex_f2.hex_b3.Def_Formalism_PairingDivisors_StatementH
import Definitions.hex_10.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_QuadraticCharNegOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Classical Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.TaylorLogMetric Formalism.MainNotions.StandardLatticesGL3 GlobalTheory.NormSum
open scoped BigOperators Pointwise
open Formalism.FrobeniusOrbits
open GlobalTheory GlobalTheory.NormSign

theorem GlobalTheory.NormSign.part_pos {R : Ranks} (H : Host R) (t : 𝓞 H.E) (B : Ideal (𝓞 H.E)) (ht0 : t ≠ 0)
    (ht : H.conj (t : H.E) = t) (hB : Ideal.span {t} = B * (H.conj • B)) :
    0 < (H.φ₀ (part H (t : H.E) (1, 1) * part H (t : H.E) (-1, 1))).re := by sorry
