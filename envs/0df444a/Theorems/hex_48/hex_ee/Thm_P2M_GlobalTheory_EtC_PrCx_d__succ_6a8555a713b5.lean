-- Prove2me | Theorems.hex_48.hex_ee.Thm_P2M_GlobalTheory_EtC_PrCx_d__succ_6a8555a713b5
-- name    : P2M_GlobalTheory_EtC_PrCx_d__succ_6a8555a713b5
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-02T23:59:11.800248+00:00
-- url     : https://prove2.me/theorems/48eefb96-7307-5717-acc1-ada61c4452ac
-- title:
--   P2 M Global Theory Et C Pr Cx d  succ 6a8555a713b5: P2 M Global Theory Et C Pr Cx d  succ 6a8555a713b5
-- statement:
--   The P2 M Global Theory Et C Pr Cx d  succ 6a8555a713b5 construction uses the P2 M Global Theory Et C Pr Cx d  succ 6a8555a713b5 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PrismChainComplexBoundaryIdentities.lean#L26-L27
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PrismChainComplexBoundaryIdentities.lean#L26-L27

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

theorem P2M_GlobalTheory_EtC_PrCx_d__succ_6a8555a713b5 {p r : ℕ} (a : SimplexCategory.mk (p + 1) ⟶ SimplexCategory.mk N) (b : SimplexCategory.mk r ⟶ SimplexCategory.mk N) :
    Pr.d₁ (⟨p + 1, r, a, b⟩ : Pr N) = ∑ i : Fin (p + 2), single ⟨p, r, δ i ≫ a, b⟩ ((-1) ^ (i : ℕ)) := by sorry

alias «GlobalTheory».«EtC».«PrCx».«d₁_succ» := P2M_GlobalTheory_EtC_PrCx_d__succ_6a8555a713b5
