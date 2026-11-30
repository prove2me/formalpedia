-- Prove2me | Theorems.hex_ac.hex_2c.Thm_GlobalTheory_LFun_eulerPoly_ne_zero
-- name    : GlobalTheory.LFun.eulerPoly_ne_zero
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T10:35:17.547159+00:00
-- url     : https://prove2.me/theorems/ac2cdb8d-8349-500e-8326-9aa5a8ac5e4f
-- title:
--   LFun: euler Poly ne zero
-- statement:
--   The LFun construction uses the euler Poly ne zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Foundations/NormEulerPolySubOneLe.lean#L50-L55
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Foundations/NormEulerPolySubOneLe.lean#L50-L55

import Mathlib
import Definitions.hex_8f.hex_e2.Def_Formalism_LocalToGlobal_UnitaryNorms_IsUnitaryNormOf
import Definitions.hex_55.hex_7e.Def_Formalism_SharpRestriction_Divisibility_SchurIrreducible
import Definitions.hex_d5.hex_57.Def_Development_AbelianVarietyTheory_Definitions_Divisors_EntireEqOfHalfPlane
import Definitions.hex_92.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_CountableIdealSummableAbsNormRpow
import Definitions.hex_40.hex_97.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NormEulerPolySubOneLe
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.LFun
open NumberField IsDedekindDomain
open Formalism.L2.Host (HChar aboveF)

theorem GlobalTheory.LFun.eulerPoly_ne_zero {B : Multiset ℂˣ} {x : ℂ} (h : ∀ b ∈ B, ‖(b : ℂ) * x‖ < 1) : eulerPoly B x ≠ 0 := by sorry
