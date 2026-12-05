-- Prove2me | Theorems.hex_b6.hex_79.Thm_GlobalTheory_LKRes_ResSplit_comp_tmul
-- name    : GlobalTheory.LKRes.ResSplit.comp_tmul
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T20:16:15.053137+00:00
-- url     : https://prove2.me/theorems/b6799bf5-2a2d-5aa6-ab18-fb42b977f5e2
-- title:
--   Res Split: comp tmul
-- statement:
--   The Res Split construction uses the comp tmul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FrobeniusPowRootOfUnity.lean#L60-L66
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FrobeniusPowRootOfUnity.lean#L60-L66

import Mathlib
import Definitions.hex_f7.hex_7b.Def_Development_AbelianVarietyTheory_Definitions_Divisors_TwOrbMEqTwOrbUOfNormal
import Definitions.hex_34.hex_e6.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_ExistsDvdQKPowSubOne
import Definitions.hex_5b.hex_cd.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_CycFieldA
import Definitions.hex_60.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FrobeniusPowRootOfUnity
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open ReciprocityTheory.DiscreteGroups.LocalClassField
open scoped TensorProduct
open GlobalTheory GlobalTheory.LKRes GlobalTheory.LKRes.ResSplit
variable (p : ℕ) [Fact p.Prime] (K : IntermediateField ℚ_[p] (PadicAlgCl p))

theorem GlobalTheory.LKRes.ResSplit.comp_tmul {f : ℕ} (hq : qK p K = p ^ f) (r i : ℕ) (a : K) (b : Qr p r) :
    ((comp p K hq r i (a ⊗ₜ[ℚ_[p]] b : K ⊗[ℚ_[p]] Qr p r) : Kn p K (r / Nat.gcd f r)) : PadicAlgCl p) =
      (a : PadicAlgCl p) * (frobK p (Q0 p) ^ i) (b : PadicAlgCl p) := by sorry
