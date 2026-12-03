-- Prove2me | Theorems.hex_a2.hex_86.Thm_P2M_GlobalTheory_EtC_PrCx_E_d__99606f6e04a2
-- name    : P2M_GlobalTheory_EtC_PrCx_E_d__99606f6e04a2
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-02T23:59:09.352963+00:00
-- url     : https://prove2.me/theorems/a2864b60-c32d-5c65-b90c-44ed5ca7aedc
-- title:
--   P2 M Global Theory Et C Pr Cx E d  99606f6e04a2: P2 M Global Theory Et C Pr Cx E d  99606f6e04a2
-- statement:
--   The P2 M Global Theory Et C Pr Cx E d  99606f6e04a2 construction uses the P2 M Global Theory Et C Pr Cx E d  99606f6e04a2 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PrismChainComplexBoundaryIdentities.lean#L56-L60
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PrismChainComplexBoundaryIdentities.lean#L56-L60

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

theorem P2M_GlobalTheory_EtC_PrCx_E_d__99606f6e04a2 (z : Pr N) : E N z.d₂ = (-1 : ℤ) ^ z.1 • z.d₂ := by sorry

alias «GlobalTheory».«EtC».«PrCx».«E_d₂» := P2M_GlobalTheory_EtC_PrCx_E_d__99606f6e04a2
