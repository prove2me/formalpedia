-- Prove2me | Theorems.hex_5a.hex_da.Thm_GlobalTheory_UnitaryCongruenceDet_det_mul_cc_det
-- name    : GlobalTheory.UnitaryCongruenceDet.det_mul_cc_det
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T11:50:33.750464+00:00
-- url     : https://prove2.me/theorems/5ada7682-0ac1-4e34-b2d5-34054f36137a
-- title:
--   Unitary Congruence Det: det mul cc det
-- statement:
--   The Unitary Congruence Det construction uses the det mul cc det property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DetEqOneUnitaryPrincipalCongruenceLevelThree.lean#L29-L37
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DetEqOneUnitaryPrincipalCongruenceLevelThree.lean#L29-L37

import Mathlib
import Definitions.hex_b0.hex_49.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_Signature
import Definitions.hex_54.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DetEqOneUnitaryPrincipalCongruenceLevelThree
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Matrix ReciprocityTheory.ChartRestriction.G.FD Polynomial
open GlobalTheory GlobalTheory.UnitaryCongruenceDet
noncomputable section
variable {E : Type} [Field E] [NumberField E] [IsCMField E]

theorem GlobalTheory.UnitaryCongruenceDet.det_mul_cc_det {r : ℕ} (G γ : Matrix (Fin r) (Fin r) E) (hG : G.det ≠ 0)
    (h : ∀ x y, herm G (γ *ᵥ x) (γ *ᵥ y) = herm G x y) :
    γ.det * cc γ.det = 1 := by sorry
