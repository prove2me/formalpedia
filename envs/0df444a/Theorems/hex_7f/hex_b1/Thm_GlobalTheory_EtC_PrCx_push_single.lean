-- Prove2me | Theorems.hex_7f.hex_b1.Thm_GlobalTheory_EtC_PrCx_push_single
-- name    : GlobalTheory.EtC.PrCx.push_single
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-02T23:59:09.305915+00:00
-- url     : https://prove2.me/theorems/7fb1e5ff-34e6-5a00-96fa-41b20973e90d
-- title:
--   Pr Cx: push single
-- statement:
--   The Pr Cx construction uses the push single property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PrismChainComplexBoundaryIdentities.lean#L158-L160
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PrismChainComplexBoundaryIdentities.lean#L158-L160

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

theorem GlobalTheory.EtC.PrCx.push_single {N M : ℕ} (θ : SimplexCategory.mk N ⟶ SimplexCategory.mk M) (z : Pr N) (c : ℤ) :
    Pr.push θ (single z c) = single (⟨z.1, z.2.1, z.2.2.1 ≫ θ, z.2.2.2 ≫ θ⟩ : Pr M) c := by sorry
