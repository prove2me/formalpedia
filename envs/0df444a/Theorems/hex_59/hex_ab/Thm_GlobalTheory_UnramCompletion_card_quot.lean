-- Prove2me | Theorems.hex_59.hex_ab.Thm_GlobalTheory_UnramCompletion_card_quot
-- name    : GlobalTheory.UnramCompletion.card_quot
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T10:21:59.728385+00:00
-- url     : https://prove2.me/theorems/59abd7e6-aedb-5000-8dda-3563664e4312
-- title:
--   Unram Completion: card quot
-- statement:
--   The Unram Completion construction uses the card quot property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/ExistsDvrFrobeniusLift.lean#L74-L94
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/ExistsDvrFrobeniusLift.lean#L74-L94

import Mathlib
import Definitions.hex_f4.hex_a7.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_GlobSpecOfExists
import Definitions.hex_c7.hex_42.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ContinuousOfValuedEq
import Definitions.hex_aa.hex_df.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_FiniteResidueFieldAdicCompletionIntegers
import Definitions.hex_d5.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsDvrFrobeniusLift
import Theorems.hex_87.hex_24.Thm_Formalism_TwoAdicCyclotomicDecomposition_AdmissibleUnits_card_quot

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain IsDedekindDomain.HeightOneSpectrum WithZero
open GlobalTheory GlobalTheory.UnramCompletion
variable {E : Type} [Field E] [NumberField E] (Q : HeightOneSpectrum (𝓞 E))

theorem GlobalTheory.UnramCompletion.card_quot {π : Q.adicCompletionIntegers E}
    (hπ : Valued.v (π : Q.adicCompletion E) = exp (-1 : ℤ)) :
    Nat.card (Q.adicCompletionIntegers E ⧸ Ideal.span {π}) = Nat.card (𝓞 E ⧸ Q.asIdeal) := by sorry
