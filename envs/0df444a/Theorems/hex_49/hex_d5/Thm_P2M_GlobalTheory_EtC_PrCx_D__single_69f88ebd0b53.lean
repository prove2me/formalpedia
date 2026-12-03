-- Prove2me | Theorems.hex_49.hex_d5.Thm_P2M_GlobalTheory_EtC_PrCx_D__single_69f88ebd0b53
-- name    : P2M_GlobalTheory_EtC_PrCx_D__single_69f88ebd0b53
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-02T23:59:09.452655+00:00
-- url     : https://prove2.me/theorems/49d525bb-bdc8-5a6a-a92a-b2475fc408ec
-- title:
--   P2 M Global Theory Et C Pr Cx D  single 69f88ebd0b53: P2 M Global Theory Et C Pr Cx D  single 69f88ebd0b53
-- statement:
--   The P2 M Global Theory Et C Pr Cx D  single 69f88ebd0b53 construction uses the P2 M Global Theory Et C Pr Cx D  single 69f88ebd0b53 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PrismChainComplexBoundaryIdentities.lean#L46-L46
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PrismChainComplexBoundaryIdentities.lean#L46-L46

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

theorem P2M_GlobalTheory_EtC_PrCx_D__single_69f88ebd0b53 (z : Pr N) (c : ℤ) : D₁ N (single z c) = c • z.d₁ := by sorry

alias «GlobalTheory».«EtC».«PrCx».«D₁_single» := P2M_GlobalTheory_EtC_PrCx_D__single_69f88ebd0b53
