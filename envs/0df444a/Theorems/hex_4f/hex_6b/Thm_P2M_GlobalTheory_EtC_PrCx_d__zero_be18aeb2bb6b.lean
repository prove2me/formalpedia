-- Prove2me | Theorems.hex_4f.hex_6b.Thm_P2M_GlobalTheory_EtC_PrCx_d__zero_be18aeb2bb6b
-- name    : P2M_GlobalTheory_EtC_PrCx_d__zero_be18aeb2bb6b
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-02T23:59:11.780457+00:00
-- url     : https://prove2.me/theorems/4f6b0a28-e9f4-5494-a0a9-7d928f82dd62
-- title:
--   P2 M Global Theory Et C Pr Cx d  zero be18aeb2bb6b: P2 M Global Theory Et C Pr Cx d  zero be18aeb2bb6b
-- statement:
--   The P2 M Global Theory Et C Pr Cx d  zero be18aeb2bb6b construction uses the P2 M Global Theory Et C Pr Cx d  zero be18aeb2bb6b property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PrismChainComplexBoundaryIdentities.lean#L24-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PrismChainComplexBoundaryIdentities.lean#L24-L24

import Definitions.hex_e0.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DivisorSupportCondition
import Definitions.hex_47.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SecClass
import Definitions.hex_18.hex_7b.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_AlternatingSumZero
import Definitions.hex_2b.hex_be.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PrismChainComplexBoundaryIdentities
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC
noncomputable section
open GlobalTheory GlobalTheory.EtC GlobalTheory.EtC.PrCx
open SimplexCategory Finsupp
variable {N : ℕ}

theorem P2M_GlobalTheory_EtC_PrCx_d__zero_be18aeb2bb6b {r : ℕ} (a : SimplexCategory.mk 0 ⟶ SimplexCategory.mk N) (b : SimplexCategory.mk r ⟶ SimplexCategory.mk N) : Pr.d₁ (⟨0, r, a, b⟩ : Pr N) = 0 := by sorry

alias «GlobalTheory».«EtC».«PrCx».«d₁_zero» := P2M_GlobalTheory_EtC_PrCx_d__zero_be18aeb2bb6b
