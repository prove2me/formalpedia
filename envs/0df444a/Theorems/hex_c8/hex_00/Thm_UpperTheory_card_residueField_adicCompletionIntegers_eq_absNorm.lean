-- Prove2me | Theorems.hex_c8.hex_00.Thm_UpperTheory_card_residueField_adicCompletionIntegers_eq_absNorm
-- name    : UpperTheory.card_residueField_adicCompletionIntegers_eq_absNorm
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T12:04:18.447026+00:00
-- url     : https://prove2.me/theorems/c8009de3-6c11-5142-93b7-d5e641a8f08b
-- title:
--   Upper Theory: card residue Field adic Completion Integers eq abs Norm
-- statement:
--   The Upper Theory construction uses the card residue Field adic Completion Integers eq abs Norm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/WhittakerHecke/CardResidueFieldAdicCompletionIntegersEqAbsNorm.lean#L6-L36
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/WhittakerHecke/CardResidueFieldAdicCompletionIntegersEqAbsNorm.lean#L6-L36

import Definitions.hex_72.hex_39.Def_Development_AutomorphicArithmetic_Foundations_LocalLanglands_RecTTransport
import Definitions.hex_9a.hex_6c.Def_Development_DiscreteGroups_GlobalIrreducibility_DzApprox
import Definitions.hex_11.hex_61.Def_Development_AutomorphicArithmetic_WhittakerHecke_CardResidueFieldAdicCompletionIntegersEqAbsNorm
import Theorems.hex_3d.hex_dc.Thm_GlobalTheory_CuspRep_CG_HasSat_card
import Theorems.hex_13.hex_f4.Thm_GlobalTheory_LFun_HasSatGL_card

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Polynomial GlobalTheory.WeilDeligne GlobalTheory.LocGL GlobalTheory.LocLanglands GlobalTheory.GLq

theorem UpperTheory.card_residueField_adicCompletionIntegers_eq_absNorm :
    ∀ {L : Type} [Field L] [NumberField L] (u : HeightOneSpectrum (𝓞 L)),
        Nat.card (IsLocalRing.ResidueField (u.adicCompletionIntegers L)) = normV u := by sorry
