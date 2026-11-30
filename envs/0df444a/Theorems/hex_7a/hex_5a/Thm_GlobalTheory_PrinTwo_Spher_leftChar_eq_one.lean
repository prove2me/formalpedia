-- Prove2me | Theorems.hex_7a.hex_5a.Thm_GlobalTheory_PrinTwo_Spher_leftChar_eq_one
-- name    : GlobalTheory.PrinTwo.Spher.leftChar_eq_one
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T10:56:12.80282+00:00
-- url     : https://prove2.me/theorems/7a5afc18-c234-421f-a04d-a2ec87e48c64
-- title:
--   Spher: left Char eq one
-- statement:
--   The Spher construction uses the left Char eq one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UnramifiedPrincipalSeriesNonzeroAtOne.lean#L66-L73
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UnramifiedPrincipalSeriesNonzeroAtOne.lean#L66-L73

import Mathlib
import Definitions.hex_76.hex_41.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WEMulNUMulTD
import Definitions.hex_89.hex_07.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsBiequivariant
import Definitions.hex_0d.hex_3b.Def_Development_AbelianVarietyTheory_Definitions_Divisors_T2SpaceGeneralLinearGroup
import Definitions.hex_78.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnramifiedPrincipalSeriesNonzeroAtOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil ValuativeRel Matrix
open scoped TensorProduct
open GlobalTheory GlobalTheory.PrinTwo GlobalTheory.PrinTwo.Spher
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
local notation "E₂" => two (stdSum (rfl : 1 + 1 = 1 + 1))

theorem GlobalTheory.PrinTwo.Spher.leftChar_eq_one {μ₁ μ₂ : kˣ →* ℂˣ} (h₁ : IsUnram μ₁) (h₂ : IsUnram μ₂) (p : parab k E₂)
    (hp : (p : GL (Fin (1 + 1)) k) ∈ KO k (Fin (1 + 1))) : leftChar μ₁ μ₂ p = 1 := by sorry
