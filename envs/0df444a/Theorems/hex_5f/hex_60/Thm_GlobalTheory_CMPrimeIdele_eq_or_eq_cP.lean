-- Prove2me | Theorems.hex_5f.hex_60.Thm_GlobalTheory_CMPrimeIdele_eq_or_eq_cP
-- name    : GlobalTheory.CMPrimeIdele.eq_or_eq_cP
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T13:50:22.764152+00:00
-- url     : https://prove2.me/theorems/5f60f5de-6583-429f-99c8-21e34aacff5d
-- title:
--   CMPrime Idele: eq or eq c P
-- statement:
--   The CMPrime Idele construction uses the eq or eq c P property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/AdelicLatticeProofs/ExistsIsPrimeIdemOfComp.lean#L182-L202
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/AdelicLatticeProofs/ExistsIsPrimeIdemOfComp.lean#L182-L202

import Mathlib
import Definitions.hex_20.hex_9e.Def_Formalism_UnipotentAdelicQuotients_ThmBInHecke
import Definitions.hex_3d.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsFiniteAdeleBaseChangeEquiv
import Definitions.hex_59.hex_27.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsAdeleRingTensorEquivInfiniteProdFinite
import Definitions.hex_64.hex_07.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ExistsIsPrimeIdemOfComp
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open HeckeCharacterZeroLocus.ThmBIn NumberField IsDedekindDomain
open scoped TensorProduct
open GlobalTheory GlobalTheory.CMPrimeIdele
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
variable {σ : E →ₐ[F] E}

theorem GlobalTheory.CMPrimeIdele.eq_or_eq_cP (hσ : IsCMExt F E σ) {P Q : HeightOneSpectrum (𝓞 E)}
    (h : Q.under (𝓞 F) = P.under (𝓞 F)) : Q = P ∨ Q = cP hσ P := by sorry
