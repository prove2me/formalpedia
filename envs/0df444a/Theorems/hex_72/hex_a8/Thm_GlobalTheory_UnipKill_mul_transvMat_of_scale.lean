-- Prove2me | Theorems.hex_72.hex_a8.Thm_GlobalTheory_UnipKill_mul_transvMat_of_scale
-- name    : GlobalTheory.UnipKill.mul_transvMat_of_scale
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-09T00:47:34.378686+00:00
-- url     : https://prove2.me/theorems/72a8c2ff-9b7c-5739-bfc3-d90bbd33b58c
-- title:
--   Unip Kill: mul transv Mat of scale
-- statement:
--   The Unip Kill construction uses the mul transv Mat of scale property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/IsometryConjTransvectionScale.lean#L25-L30
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/IsometryConjTransvectionScale.lean#L25-L30

import Mathlib
import Definitions.hex_a8.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_OneAddSmulVecMulVecMulVec
import Definitions.hex_50.hex_52.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsometryConjTransvectionScale
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.UnipKill
open ReciprocityTheory.ChartRestriction.G.FD NumberField

theorem GlobalTheory.UnipKill.mul_transvMat_of_scale : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (N : ℕ)
    (G g : Matrix (Fin N) (Fin N) E) (ξ : Fin N → E) (ε : E), IsIsom G g → g.mulVec ξ = ε • ξ →
    cc ε = ε → ε ≠ 0 → ∀ α : E, g * transvMat G ξ α = transvMat G ξ (ε ^ 2 * α) * g := by sorry
