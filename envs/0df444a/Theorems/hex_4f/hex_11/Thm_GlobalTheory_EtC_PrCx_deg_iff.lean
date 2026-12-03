-- Prove2me | Theorems.hex_4f.hex_11.Thm_GlobalTheory_EtC_PrCx_deg_iff
-- name    : GlobalTheory.EtC.PrCx.deg_iff
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-02T23:59:06.623325+00:00
-- url     : https://prove2.me/theorems/4f11d3b3-c23f-5da2-8dc2-b4c45a7f89eb
-- title:
--   Pr Cx: deg iff
-- statement:
--   The Pr Cx construction uses the deg iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PrismChainComplexBoundaryIdentities.lean#L200-L202
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PrismChainComplexBoundaryIdentities.lean#L200-L202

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

theorem GlobalTheory.EtC.PrCx.deg_iff {N : ℕ} (k : ℕ) (c : Pr N →₀ ℤ) :
    Pr.Deg k c ↔ c ∈ supported ℤ ℤ {z : Pr N | z.1 + z.2.1 = k} := by sorry
