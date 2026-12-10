-- Prove2me | Theorems.hex_5e.hex_02.Thm_GlobalTheory_PolFan_evalZ_eq_of_nsmul_eq_sum
-- name    : GlobalTheory.PolFan.evalZ_eq_of_nsmul_eq_sum
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-10T11:54:09.19256+00:00
-- url     : https://prove2.me/theorems/5e02efec-7cb9-5e03-827f-e296cd7944bc
-- title:
--   Pol Fan: eval Z eq of nsmul eq sum
-- statement:
--   The Pol Fan construction uses the eval Z eq of nsmul eq sum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsInvFunEqMinIntLinearFormsOnCones.lean#L10-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsInvFunEqMinIntLinearFormsOnCones.lean#L10-L24

import Mathlib
import Definitions.hex_6c.hex_24.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_SumMulEqZeroOfSumToReal
import Definitions.hex_5e.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsInvFunEqMinIntLinearFormsOnCones
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.PolFan GlobalTheory.LocM
noncomputable section
open GlobalTheory GlobalTheory.PolFan

theorem GlobalTheory.PolFan.evalZ_eq_of_nsmul_eq_sum {O : Type} [CommRing O] {X : Type} [AddCommGroup X] [Module O X] [Module.Finite O X]
    {φ : InvFun O} {m : ℕ} {γ : Fin m → LinearMap.BilinForm ℤ X} (h : φ.LinearOn γ) {b : LinearMap.BilinForm ℤ X} {k : ℕ}
    (hk : 0 < k) {cf : Fin m → ℕ} (he : k • b = ∑ j, cf j • γ j) :
    φ.evalZ b = ∑ j, ((cf j : ℝ) / k) * φ.evalZ (γ j) := by sorry
