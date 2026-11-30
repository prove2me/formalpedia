-- Prove2me | Theorems.hex_b3.hex_2c.Thm_GlobalTheory_TameRootSurj_irreducible_X_pow_sub_C
-- name    : GlobalTheory.TameRootSurj.irreducible_X_pow_sub_C
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T04:32:08.034779+00:00
-- url     : https://prove2.me/theorems/b32c6803-c003-5e0d-aa56-71b08d204760
-- title:
--   Tame Root Surj: irreducible X pow sub C
-- statement:
--   The Tame Root Surj construction uses the irreducible X pow sub C property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsInertiaTameCharPrimitiveRootOfUniformizerR.lean#L12-L33
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsInertiaTameCharPrimitiveRootOfUniformizerR.lean#L12-L33

import Mathlib
import Definitions.hex_19.hex_c2.Def_Formalism_LocalToGlobal_NormalizedHeckeFactors_RingHomOfBaseOrderToFraction
import Definitions.hex_e9.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MemZpowersOfTameGen
import Definitions.hex_8c.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsTameGenAtOfValuationSubring
import Definitions.hex_ec.hex_10.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsCongOfCongOnFixed
import Definitions.hex_92.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsInertiaTameCharPrimitiveRootOfUniformizerR
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain
open GlobalTheory GlobalTheory.TameRootSurj
open Formalism.ConjugateSelfDual ReciprocityTheory.Gal Polynomial

theorem GlobalTheory.TameRootSurj.irreducible_X_pow_sub_C {E : Type} [Field E] [NumberField E]
    (P : HeightOneSpectrum (𝓞 E)) {L : ℕ} (hL : 0 < L) {ϖ : 𝓞 E}
    (hmem : ϖ ∈ P.asIdeal) (hnot : ϖ ∉ P.asIdeal ^ 2) :
    Irreducible (X ^ L - C (ϖ : E)) := by sorry
