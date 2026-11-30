-- Prove2me | Theorems.hex_d1.hex_73.Thm_GlobalTheory_AffineThickening_Lifts_mul
-- name    : GlobalTheory.AffineThickening.Lifts.mul
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-24T19:57:32.528404+00:00
-- url     : https://prove2.me/theorems/d173d43a-6397-4fc2-a593-31e7cedac80f
-- title:
--   Lifts: mul
-- statement:
--   The Lifts construction uses the mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/UniformizationProofs/IsAffineOfIsAffinePullbackQuotientOfIsNilpotent.lean#L62-L64
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/UniformizationProofs/IsAffineOfIsAffinePullbackQuotientOfIsNilpotent.lean#L62-L64

import Mathlib
import Definitions.hex_59.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsUniqueZpowMulAppLE
import Definitions.hex_d9.hex_74.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_IsAffineOfIsAffinePullbackQuotientOfIsNilpotent
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry TopologicalSpace Opposite
universe u
open GlobalTheory GlobalTheory.AffineThickening
variable {Z Y : Scheme.{u}} (i : Z ⟶ Y)
variable {i}
open GlobalTheory.AffineThickening.Lifts
variable {U V : Y.Opens} {a b : Γ(Y, U)} {r s : Γ(Z, ⊤)}

theorem GlobalTheory.AffineThickening.Lifts.mul (ha : Lifts i U a r) (hb : Lifts i U b s) : Lifts i U (a * b) (r * s) := by sorry
